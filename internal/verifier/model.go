// Package verifier implements an offline acceptance verifier for a
// content-addressed, generational checkpoint store.
//
// The store is described by five things (see PROMPT.txt):
//
//   - a checkpoint parent chain (a version DAG, which may fork and merge),
//   - shard blocks (a shard digest plus the object generation it was written at),
//   - group commit marks (transaction groups whose shards must move together),
//   - object generations (monotonic per-shard rewrite counters),
//   - member retirement records (withdrawal records plus the crash cut at
//     which the retirement ledger stopped being persisted).
//
// The verifier is deliberately offline: it reads a JSON description, walks the
// closed graph, and emits a verdict for every candidate recovery point. It
// never performs I/O beyond reading the input file and writing the report.
package verifier

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"sort"
	"strconv"
	"strings"
)

// Scope says how far a withdrawal record reaches.
type Scope string

const (
	// ScopeSubtree retires the member itself and every nested sub-path
	// ("m" covers "m", "m/x", "m/x/y", ...). This is the default and
	// implements "deletion covers the lower bound of subdirectories".
	ScopeSubtree Scope = "subtree"
	// ScopeMember retires exactly the named member.
	ScopeMember Scope = "member"
	// ScopeGlobal retires every member at or below the boundary generation.
	ScopeGlobal Scope = "global"
)

// Version is one checkpoint. Parents may be empty (a root) or contain one or
// more ids (a merge). Parent "0", "" and JSON null all mean "root".
type Version struct {
	ID      string
	Parents []string
}

// Block is an incremental shard block: digest Digest, object generation Gen,
// committed under checkpoint Version.
//
// Shard is the addressable shard path (the digest in the compact dialect).
// Member is the owning member path, when the input distinguishes it from the
// shard path. Withdrawal records match against both.
type Block struct {
	Version string `json:"version"`
	Shard   string `json:"shard"`
	Member  string `json:"member,omitempty"`
	Digest  string `json:"digest"`
	Gen     int    `json:"generation"`
}

// Group is a transaction group. Every shard in Shards must be recovered from
// a single complete group version. CommitMarks optionally pins the group to
// explicit versions; when absent the commit marks are derived from the block
// population (a group is committed at v when every shard has a block at v).
type Group struct {
	ID          string
	Shards      []string
	CommitMarks []string
}

// Withdrawal is a member retirement record. Boundary is the generation at
// which the member was retired; the ledger that holds it has an independent
// persistence boundary (see CrashCuts).
//
// Targets optionally names exact shard paths this record retires; when empty
// the record is matched against Shard/Member by Scope.
type Withdrawal struct {
	Member   string   `json:"member"`
	Boundary int      `json:"boundary"`
	Scope    Scope    `json:"scope"`
	Targets  []string `json:"targets,omitempty"`
}

// Dataset is the parsed input.
type Dataset struct {
	Versions    []Version
	Blocks      []Block
	Groups      []Group
	Withdrawals []Withdrawal
	CrashCuts   []int
	Candidates  []string
	// CommitMarks maps a group id to the versions at which that group is
	// known to have committed. It supplements the per-group marks.
	CommitMarks map[string][]string
}

// Graph is the validated, indexed checkpoint DAG.
type Graph struct {
	Order     []string
	Parents   map[string][]string
	Children  map[string][]string
	Ancestors map[string]map[string]bool // includes the version itself
	Epoch     map[string]int             // topological index, stable order
}

// Build validates the version list and computes ancestry.
func (d *Dataset) Build() (*Graph, error) {
	ids := make(map[string]*Version, len(d.Versions))
	for i := range d.Versions {
		v := &d.Versions[i]
		if v.ID == "" {
			return nil, fmt.Errorf("version %d has an empty id", i)
		}
		if _, dup := ids[v.ID]; dup {
			return nil, fmt.Errorf("duplicate version %q", v.ID)
		}
		ids[v.ID] = v
	}
	// Normalise root parents and reject dangling references.
	parents := make(map[string][]string, len(ids))
	for id, v := range ids {
		var ps []string
		for _, p := range v.Parents {
			p = strings.TrimSpace(p)
			if p == "" || p == "0" || p == "-" {
				continue
			}
			if _, ok := ids[p]; !ok {
				return nil, fmt.Errorf("version %q refers to unknown parent %q", id, p)
			}
			if p == id {
				return nil, fmt.Errorf("version %q is its own parent", id)
			}
			ps = append(ps, p)
		}
		parents[id] = ps
	}

	// Kahn topological order. Ordering is stable: ready nodes are taken in
	// lexicographic order so reports are reproducible across runs.
	indeg := make(map[string]int, len(ids))
	children := make(map[string][]string, len(ids))
	for id, ps := range parents {
		indeg[id] = len(ps)
		for _, p := range ps {
			children[p] = append(children[p], id)
		}
	}
	for id := range children {
		sort.Strings(children[id])
	}
	var ready []string
	for id := range ids {
		if indeg[id] == 0 {
			ready = append(ready, id)
		}
	}
	sort.Strings(ready)
	order := make([]string, 0, len(ids))
	for len(ready) > 0 {
		cur := ready[0]
		ready = ready[1:]
		order = append(order, cur)
		for _, ch := range children[cur] {
			indeg[ch]--
			if indeg[ch] == 0 {
				ready = append(ready, ch)
				sort.Strings(ready)
			}
		}
	}
	if len(order) != len(ids) {
		return nil, fmt.Errorf("checkpoint parent chain contains a cycle")
	}

	epoch := make(map[string]int, len(order))
	for i, id := range order {
		epoch[id] = i
	}

	// Ancestor closure, memoised over the topological order.
	anc := make(map[string]map[string]bool, len(order))
	for _, id := range order {
		set := map[string]bool{id: true}
		for _, p := range parents[id] {
			for a := range anc[p] {
				set[a] = true
			}
		}
		anc[id] = set
	}
	// Fill empty child sets so the map is total.
	for _, id := range order {
		if _, ok := children[id]; !ok {
			children[id] = nil
		}
	}
	return &Graph{
		Order:     order,
		Parents:   parents,
		Children:  children,
		Ancestors: anc,
		Epoch:     epoch,
	}, nil
}

// IsAncestor reports whether a is in the ancestor closure of b (reflexive).
func (g *Graph) IsAncestor(a, b string) bool {
	set, ok := g.Ancestors[b]
	if !ok {
		return false
	}
	return set[a]
}

// Candidates returns the recovery points to audit. When the input does not
// pin candidates, every checkpoint in the DAG is a candidate.
func (d *Dataset) CandidatesList(g *Graph) []string {
	if len(d.Candidates) > 0 {
		out := make([]string, 0, len(d.Candidates))
		for _, c := range d.Candidates {
			if _, ok := g.Epoch[c]; ok {
				out = append(out, c)
			}
		}
		return out
	}
	return append([]string(nil), g.Order...)
}

// ---------------------------------------------------------------------------
// JSON parsing
//
// Two dialects are accepted:
//
//  1. the compact tuple dialect used by task/branch-crash.json:
//
//     {
//     "versions":    [["p", 0], ["a", "p"], ["b", "p"]],
//     "blocks":      [["a", "x", 2], ["b", "y", 1]],
//     "groups":      [["tx", ["x", "y"]]],
//     "withdrawals": [["m", 3]],
//     "crashCuts":   [1, 2, 3]
//     }
//
//  2. an object dialect with named fields, which also carries optional
//     commitMarks, scope, and candidates. See README.md for the schema.
//
// Both normalise to Dataset.
// ---------------------------------------------------------------------------

// LoadDataset reads a JSON file from disk.
func LoadDataset(path string) (*Dataset, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return ParseDataset(data)
}

// ParseDataset parses either dialect.
func ParseDataset(data []byte) (*Dataset, error) {
	dec := json.NewDecoder(bytes.NewReader(bytes.TrimSpace(data)))
	dec.UseNumber()
	var root any
	if err := dec.Decode(&root); err != nil {
		return nil, fmt.Errorf("invalid JSON: %w", err)
	}
	obj, ok := root.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("top-level JSON value must be an object")
	}
	d := &Dataset{}
	var err error
	if d.Versions, err = parseVersions(obj["versions"]); err != nil {
		return nil, fmt.Errorf("versions: %w", err)
	}
	if d.Blocks, err = parseBlocks(obj["blocks"]); err != nil {
		return nil, fmt.Errorf("blocks: %w", err)
	}
	if d.Groups, err = parseGroups(obj["groups"]); err != nil {
		return nil, fmt.Errorf("groups: %w", err)
	}
	if d.Withdrawals, err = parseWithdrawals(obj["withdrawals"]); err != nil {
		return nil, fmt.Errorf("withdrawals: %w", err)
	}
	if v, ok := obj["crashCuts"]; ok {
		if d.CrashCuts, err = parseInts(v); err != nil {
			return nil, fmt.Errorf("crashCuts: %w", err)
		}
	}
	if v, ok := obj["candidates"]; ok {
		if d.Candidates, err = parseStrings(v); err != nil {
			return nil, fmt.Errorf("candidates: %w", err)
		}
	}
	if v, ok := obj["commitMarks"]; ok {
		if d.CommitMarks, err = parseMarkMap(v); err != nil {
			return nil, fmt.Errorf("commitMarks: %w", err)
		}
	}
	// Promote the side-table into the groups so one representation drives the
	// audit.
	if d.CommitMarks != nil {
		for i := range d.Groups {
			g := &d.Groups[i]
			if marks, ok := d.CommitMarks[g.ID]; ok {
				g.CommitMarks = append(g.CommitMarks, marks...)
			}
		}
	}
	return d, nil
}

func parseMarkMap(v any) (map[string][]string, error) {
	obj, ok := v.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("must be an object mapping group id to version list")
	}
	out := make(map[string][]string, len(obj))
	for id, raw := range obj {
		marks, err := parseStrings(raw)
		if err != nil {
			return nil, fmt.Errorf("group %q: %w", id, err)
		}
		out[id] = marks
	}
	return out, nil
}

func parseVersions(v any) ([]Version, error) {
	items, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("must be an array")
	}
	out := make([]Version, 0, len(items))
	for i, raw := range items {
		switch it := raw.(type) {
		case []any:
			if len(it) < 1 || len(it) > 2 {
				return nil, fmt.Errorf("item %d: expected [id] or [id, parent]", i)
			}
			id, err := asString(it[0])
			if err != nil {
				return nil, fmt.Errorf("item %d: %w", i, err)
			}
			var parents []string
			if len(it) == 2 {
				parents, err = parseParent(it[1])
				if err != nil {
					return nil, fmt.Errorf("item %d: %w", i, err)
				}
			}
			out = append(out, Version{ID: id, Parents: parents})
		case map[string]any:
			id, err := asString(it["id"])
			if err != nil {
				return nil, fmt.Errorf("item %d: id: %w", i, err)
			}
			var parents []string
			if p, ok := it["parents"]; ok {
				parents, err = parseParent(p)
				if err != nil {
					return nil, fmt.Errorf("item %d: parents: %w", i, err)
				}
			} else if p, ok := it["parent"]; ok {
				parents, err = parseParent(p)
				if err != nil {
					return nil, fmt.Errorf("item %d: parent: %w", i, err)
				}
			}
			out = append(out, Version{ID: id, Parents: parents})
		default:
			return nil, fmt.Errorf("item %d: expected array or object", i)
		}
	}
	return out, nil
}

func parseParent(v any) ([]string, error) {
	switch p := v.(type) {
	case nil:
		return nil, nil
	case string:
		if p == "" || p == "0" || p == "-" {
			return nil, nil
		}
		return []string{p}, nil
	case json.Number:
		n, err := p.Int64()
		if err != nil {
			return nil, err
		}
		if n == 0 {
			return nil, nil
		}
		return []string{p.String()}, nil
	case float64:
		if p == 0 {
			return nil, nil
		}
		return []string{strconv.FormatFloat(p, 'f', -1, 64)}, nil
	case []any:
		var out []string
		for i, e := range p {
			s, err := asString(e)
			if err != nil {
				return nil, fmt.Errorf("parent %d: %w", i, err)
			}
			if s != "" && s != "0" && s != "-" {
				out = append(out, s)
			}
		}
		return out, nil
	default:
		return nil, fmt.Errorf("expected parent id, 0, or array of ids")
	}
}

func parseBlocks(v any) ([]Block, error) {
	items, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("must be an array")
	}
	out := make([]Block, 0, len(items))
	for i, raw := range items {
		switch it := raw.(type) {
		case []any:
			if len(it) < 3 || len(it) > 4 {
				return nil, fmt.Errorf("item %d: expected [version, digest, generation] or [version, path, digest, generation]", i)
			}
			ver, err := asString(it[0])
			if err != nil {
				return nil, fmt.Errorf("item %d: version: %w", i, err)
			}
			var shard, member string
			var dig string
			var gen int
			if len(it) == 4 {
				shard, err = asString(it[1])
				if err != nil {
					return nil, fmt.Errorf("item %d: shard: %w", i, err)
				}
				dig, err = asString(it[2])
				if err != nil {
					return nil, fmt.Errorf("item %d: digest: %w", i, err)
				}
				gen, err = asInt(it[3])
				if err != nil {
					return nil, fmt.Errorf("item %d: generation: %w", i, err)
				}
			} else {
				dig, err = asString(it[1])
				if err != nil {
					return nil, fmt.Errorf("item %d: digest: %w", i, err)
				}
				gen, err = asInt(it[2])
				if err != nil {
					return nil, fmt.Errorf("item %d: generation: %w", i, err)
				}
				shard = dig
			}
			if member == "" {
				member = shard
			}
			out = append(out, Block{Version: ver, Shard: shard, Member: member, Digest: dig, Gen: gen})
		case map[string]any:
			ver, err := asString(it["version"])
			if err != nil {
				return nil, fmt.Errorf("item %d: version: %w", i, err)
			}
			shard := ""
			if s, ok := it["shard"]; ok {
				if shard, err = asString(s); err != nil {
					return nil, fmt.Errorf("item %d: shard: %w", i, err)
				}
			}
			dig, err := asString(it["digest"])
			if err != nil {
				return nil, fmt.Errorf("item %d: digest: %w", i, err)
			}
			if shard == "" {
				shard = dig
			}
			member := shard
			if m, ok := it["member"]; ok {
				if member, err = asString(m); err != nil {
					return nil, fmt.Errorf("item %d: member: %w", i, err)
				}
			}
			gen, err := asInt(it["generation"])
			if err != nil {
				return nil, fmt.Errorf("item %d: generation: %w", i, err)
			}
			out = append(out, Block{Version: ver, Shard: shard, Member: member, Digest: dig, Gen: gen})
		default:
			return nil, fmt.Errorf("item %d: expected array or object", i)
		}
	}
	return out, nil
}

func parseGroups(v any) ([]Group, error) {
	items, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("must be an array")
	}
	out := make([]Group, 0, len(items))
	for i, raw := range items {
		switch it := raw.(type) {
		case []any:
			if len(it) < 2 || len(it) > 3 {
				return nil, fmt.Errorf("item %d: expected [id, [shards...]] or [id, [shards...], [marks...]]", i)
			}
			id, err := asString(it[0])
			if err != nil {
				return nil, fmt.Errorf("item %d: id: %w", i, err)
			}
			var shards []string
			if shards, err = parseStrings(it[1]); err != nil {
				return nil, fmt.Errorf("item %d: shards: %w", i, err)
			}
			var marks []string
			if len(it) == 3 {
				if marks, err = parseStrings(it[2]); err != nil {
					return nil, fmt.Errorf("item %d: commitMarks: %w", i, err)
				}
			}
			out = append(out, Group{ID: id, Shards: shards, CommitMarks: marks})
		case map[string]any:
			id, err := asString(it["id"])
			if err != nil {
				return nil, fmt.Errorf("item %d: id: %w", i, err)
			}
			var shards []string
			if s, ok := it["shards"]; ok {
				if shards, err = parseStrings(s); err != nil {
					return nil, fmt.Errorf("item %d: shards: %w", i, err)
				}
			}
			var marks []string
			if m, ok := it["commitMarks"]; ok {
				if marks, err = parseStrings(m); err != nil {
					return nil, fmt.Errorf("item %d: commitMarks: %w", i, err)
				}
			}
			out = append(out, Group{ID: id, Shards: shards, CommitMarks: marks})
		default:
			return nil, fmt.Errorf("item %d: expected array or object", i)
		}
	}
	return out, nil
}

func parseWithdrawals(v any) ([]Withdrawal, error) {
	items, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("must be an array")
	}
	out := make([]Withdrawal, 0, len(items))
	for i, raw := range items {
		switch it := raw.(type) {
		case []any:
			if len(it) < 2 || len(it) > 4 {
				return nil, fmt.Errorf("item %d: expected [member, boundary] (+ optional scope, targets)", i)
			}
			member, err := asString(it[0])
			if err != nil {
				return nil, fmt.Errorf("item %d: member: %w", i, err)
			}
			boundary, err := asInt(it[1])
			if err != nil {
				return nil, fmt.Errorf("item %d: boundary: %w", i, err)
			}
			scope := ScopeSubtree
			var targets []string
			if len(it) >= 3 {
				if scope, err = asScope(it[2]); err != nil {
					return nil, fmt.Errorf("item %d: scope: %w", i, err)
				}
			}
			if len(it) == 4 {
				if targets, err = parseStrings(it[3]); err != nil {
					return nil, fmt.Errorf("item %d: targets: %w", i, err)
				}
			}
			out = append(out, Withdrawal{Member: member, Boundary: boundary, Scope: scope, Targets: targets})
		case map[string]any:
			member, err := asString(it["member"])
			if err != nil {
				return nil, fmt.Errorf("item %d: member: %w", i, err)
			}
			boundary, err := asInt(it["boundary"])
			if err != nil {
				return nil, fmt.Errorf("item %d: boundary: %w", i, err)
			}
			scope := ScopeSubtree
			if s, ok := it["scope"]; ok {
				if scope, err = asScope(s); err != nil {
					return nil, fmt.Errorf("item %d: scope: %w", i, err)
				}
			}
			var targets []string
			if t, ok := it["targets"]; ok {
				if targets, err = parseStrings(t); err != nil {
					return nil, fmt.Errorf("item %d: targets: %w", i, err)
				}
			}
			out = append(out, Withdrawal{Member: member, Boundary: boundary, Scope: scope, Targets: targets})
		default:
			return nil, fmt.Errorf("item %d: expected array or object", i)
		}
	}
	return out, nil
}

func asScope(v any) (Scope, error) {
	s, err := asString(v)
	if err != nil {
		return "", err
	}
	switch Scope(strings.ToLower(strings.TrimSpace(s))) {
	case ScopeSubtree:
		return ScopeSubtree, nil
	case ScopeMember:
		return ScopeMember, nil
	case ScopeGlobal:
		return ScopeGlobal, nil
	default:
		return "", fmt.Errorf("unknown scope %q (want subtree, member, or global)", s)
	}
}

func asString(v any) (string, error) {
	switch s := v.(type) {
	case string:
		return s, nil
	case json.Number:
		return s.String(), nil
	case float64:
		return strconv.FormatFloat(s, 'f', -1, 64), nil
	case bool:
		return strconv.FormatBool(s), nil
	default:
		return "", fmt.Errorf("expected a string, got %T", v)
	}
}

func asInt(v any) (int, error) {
	switch n := v.(type) {
	case json.Number:
		i, err := n.Int64()
		if err != nil {
			return 0, fmt.Errorf("%q is not an integer", n.String())
		}
		return int(i), nil
	case float64:
		if n != float64(int(n)) {
			return 0, fmt.Errorf("%v is not an integer", n)
		}
		return int(n), nil
	case string:
		i, err := strconv.Atoi(strings.TrimSpace(n))
		if err != nil {
			return 0, fmt.Errorf("%q is not an integer", n)
		}
		return i, nil
	default:
		return 0, fmt.Errorf("expected an integer, got %T", v)
	}
}

func parseInts(v any) ([]int, error) {
	items, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("must be an array")
	}
	out := make([]int, 0, len(items))
	for i, raw := range items {
		n, err := asInt(raw)
		if err != nil {
			return nil, fmt.Errorf("item %d: %w", i, err)
		}
		out = append(out, n)
	}
	sort.Ints(out)
	return out, nil
}

func parseStrings(v any) ([]string, error) {
	items, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("must be an array")
	}
	out := make([]string, 0, len(items))
	for i, raw := range items {
		s, err := asString(raw)
		if err != nil {
			return nil, fmt.Errorf("item %d: %w", i, err)
		}
		out = append(out, s)
	}
	return out, nil
}
