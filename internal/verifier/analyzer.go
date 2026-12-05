package verifier

import (
	"fmt"
	"sort"
	"strings"
)

// Semantics, in one place.
//
//   * A checkpoint is a node in the parent DAG. A block (version, shard,
//     digest, generation) is written while checkpoint `version` is current.
//   * The materialised state of shard s at checkpoint v is the block for s
//     written at the newest ancestor-or-self of v (largest topological rank).
//     Checkpoint v is *complete* for a group when every group shard has a
//     materialised block at v.
//   * A transaction group may only be recovered from a single complete
//     checkpoint: all of its shards come from that one snapshot. Reading x
//     from the snapshot at v and y from the snapshot at w is version mixing
//     and is never a legal recovery.
//   * Across groups, the selected checkpoints need only share a common
//     ancestor, so a recovery may legitimately draw different groups from
//     different branches (siblings under one root). Selecting versions with no
//     common ancestor at all is forbidden: that would stitch together
//     disconnected histories.
//   * Within one transaction group there is exactly one selected checkpoint
//     and every shard of that group is read from its snapshot. Mixing shards
//     of one group across checkpoints is never legal.
//   * A retirement record (member, boundary, scope) is a tombstone: after the
//     retirement takes effect, no object of that member may be read at a
//     generation <= boundary. An object re-created at a generation > boundary
//     is a new generation and is legal.
//   * The retirement ledger is persisted independently of the data, at a
//     crash cut c. The ledger snapshot recoverable at c contains exactly the
//     retirements with boundary <= c. Because the recovery tool can be handed
//     any recoverable snapshot, a recovery is safe only if it is compatible
//     with *every* recoverable snapshot -- including the oldest one, which
//     knows the fewest retirements. A candidate is unsafe when some
//     structurally legal recovery is incompatible with some recoverable
//     snapshot: it would resurrect a member that ledger knew was retired.
//
// The audit is offline and exhaustive. Inputs are small, so plans are
// enumerated rather than symbolically solved; maxPlans bounds a malformed
// dataset.

// Verdict is the classification of a candidate recovery point.
type Verdict string

const (
	// Safe: every structurally legal recovery at the point is free of
	// resurrection under every admissible ledger interpretation.
	Safe Verdict = "safe"
	// Unsafe: some admissible interpretation admits a structurally legal
	// recovery that resurrects a retired member.
	Unsafe Verdict = "unsafe"
	// Incomplete: no structurally legal recovery exists; at least one
	// transaction group cannot be completed by any complete checkpoint.
	Incomplete Verdict = "incomplete"
)

// Report is the whole audit result.
type Report struct {
	Candidates []CandidateReport `json:"candidates"`
	Total      int               `json:"total"`
	Safe       int               `json:"safe"`
	Unsafe     int               `json:"unsafe"`
	Incomplete int               `json:"incomplete"`
}

// CandidateReport is the audit result for one recovery point.
type CandidateReport struct {
	Point      string          `json:"point"`
	Verdict    Verdict         `json:"verdict"`
	Proof      *Proof          `json:"proof,omitempty"`
	UnsafeWit  *UnsafeWitness  `json:"unsafeWitness,omitempty"`
	MissingWit *MissingWitness `json:"missingWitness,omitempty"`
	// Touched is every checkpoint whose block table was consulted while
	// auditing this point. By construction these are ancestors of Point; the
	// incremental tests use it to prove unrelated checkpoints are never
	// visited.
	Touched []string `json:"touched"`
	Notes   []string `json:"notes,omitempty"`
}

// Read is one shard read. Version is the selected group checkpoint; WrittenAt
// is the checkpoint that actually wrote the block materialised into the
// snapshot.
type Read struct {
	Group     string `json:"group"`
	Version   string `json:"version"`
	Shard     string `json:"shard"`
	WrittenAt string `json:"writtenAt"`
	Digest    string `json:"digest"`
	Gen       int    `json:"gen"`
}

// GroupRead is the selection of one group checkpoint.
type GroupRead struct {
	Group   string `json:"group"`
	Version string `json:"version"`
}

// Proof certifies a safe candidate.
type Proof struct {
	CheckedPlans int             `json:"checkedPlans"`
	CheckedCuts  []int           `json:"checkedCuts"`
	SharedPoints []string        `json:"sharedPoints"`
	Evidence     []BlockEvidence `json:"evidence"`
	Argument     string          `json:"argument"`
}

// BlockEvidence is one materialised read and how it escapes every retirement.
type BlockEvidence struct {
	Version  string `json:"selectedVersion"`
	Written  string `json:"writtenAt"`
	Shard    string `json:"shard"`
	Digest   string `json:"digest"`
	Gen      int    `json:"gen"`
	Covers   bool   `json:"covered"`
	Boundary int    `json:"boundary"`
	Verdict  string `json:"verdict"`
	Detail   string `json:"detail"`
}

// UnsafeWitness is a shortest unsafe recovery sequence: a single group read
// (PrefixLen 1) already exhibits the resurrection; the rest of the plan is
// listed so the offending read can be seen inside a complete legal recovery.
type UnsafeWitness struct {
	Sequence  []Read      `json:"sequence"`
	PrefixLen int         `json:"prefixLen"`
	Plan      []GroupRead `json:"plan"`
	Cut       int         `json:"cut"`
	Offender  Read        `json:"offender"`
	Retire    Withdrawal  `json:"retirement"`
	Effective int         `json:"effectiveLedgerGeneration"`
	Argument  string      `json:"argument"`
}

// MissingWitness is the minimal set of blocks whose addition makes some
// structurally legal recovery exist.
type MissingWitness struct {
	Missing          []MissingBlock `json:"missing"`
	Count            int            `json:"count"`
	Plan             []GroupRead    `json:"plan,omitempty"`
	NoCommonAncestor bool           `json:"noCommonAncestor,omitempty"`
	BrokenGroup      string         `json:"brokenGroup,omitempty"`
	Argument         string         `json:"argument"`
}

// MissingBlock names a block that must be supplied.
type MissingBlock struct {
	Version string `json:"version"`
	Shard   string `json:"shard"`
	Group   string `json:"group"`
}

// Engine is the audit state.
type Engine struct {
	d     *Dataset
	g     *Graph
	idx   map[string]map[string]*Block // version -> shard -> block
	notes []string

	touched map[string]bool // reset per candidate
}

// NewEngine validates the dataset and builds the indexes.
func NewEngine(d *Dataset) (*Engine, error) {
	g, err := d.Build()
	if err != nil {
		return nil, err
	}
	e := &Engine{
		d:   d,
		g:   g,
		idx: make(map[string]map[string]*Block),
	}
	for i := range d.Blocks {
		b := &d.Blocks[i]
		if _, ok := g.Epoch[b.Version]; !ok {
			e.notes = append(e.notes, fmt.Sprintf("block %q/%q names unknown checkpoint %q; ignored", b.Version, b.Shard, b.Version))
			continue
		}
		if b.Shard == "" {
			return nil, fmt.Errorf("block at checkpoint %q has an empty shard path", b.Version)
		}
		if b.Member == "" {
			b.Member = b.Shard
		}
		if e.idx[b.Version] == nil {
			e.idx[b.Version] = make(map[string]*Block)
		}
		if prev, dup := e.idx[b.Version][b.Shard]; dup {
			if prev.Digest != b.Digest || prev.Gen != b.Gen {
				return nil, fmt.Errorf(
					"conflicting blocks at %s/%s: (%s,%d) vs (%s,%d)",
					b.Version, b.Shard, prev.Digest, prev.Gen, b.Digest, b.Gen)
			}
			e.notes = append(e.notes, fmt.Sprintf("duplicate identical block at %s/%s", b.Version, b.Shard))
			continue
		}
		e.idx[b.Version][b.Shard] = b
	}
	return e, nil
}

// Graph returns the parsed checkpoint DAG (for tests and the incremental
// comparator).
func (e *Engine) Graph() *Graph { return e.g }

// Dataset returns the parsed input.
func (e *Engine) Dataset() *Dataset { return e.d }

func (e *Engine) touch(v string) { e.touched[v] = true }

// Analyze runs the audit for every candidate and returns the report.
func (e *Engine) Analyze() *Report {
	rep := &Report{}
	for _, r := range e.d.CandidatesList(e.g) {
		e.touched = make(map[string]bool)
		cr := e.analyzePoint(r)
		cr.Notes = append(cr.Notes, e.notes...)
		for v := range e.touched {
			cr.Touched = append(cr.Touched, v)
		}
		sort.Strings(cr.Touched)
		rep.Candidates = append(rep.Candidates, cr)
		switch cr.Verdict {
		case Safe:
			rep.Safe++
		case Unsafe:
			rep.Unsafe++
		case Incomplete:
			rep.Incomplete++
		}
	}
	rep.Total = len(rep.Candidates)
	return rep
}

func (e *Engine) analyzePoint(r string) CandidateReport {
	cr := CandidateReport{Point: r}
	if len(e.d.Groups) == 0 {
		cr.Verdict = Safe
		cr.Proof = &Proof{Argument: "no transaction groups are declared, so there is nothing to recover"}
		return cr
	}

	cands := make([][]string, len(e.d.Groups))
	anyEmpty := false
	for i, gr := range e.d.Groups {
		cands[i] = e.admissibleVersions(r, gr)
		if len(cands[i]) == 0 {
			anyEmpty = true
		}
	}

	plans, broken := e.enumerate(cands)
	if anyEmpty || len(plans) == 0 {
		cr.Verdict = Incomplete
		if broken != nil && !anyEmpty {
			cr.MissingWit = broken
		} else {
			cr.MissingWit = e.missingWitness(r, cands)
		}
		return cr
	}

	cuts := e.cuts()
	var unsafe *UnsafeWitness
	for _, plan := range plans {
		for _, c := range cuts {
			if u := e.checkPlan(plan, c); u != nil && (unsafe == nil || betterUnsafe(u, unsafe)) {
				unsafe = u
			}
		}
	}
	if unsafe != nil {
		cr.Verdict = Unsafe
		cr.UnsafeWit = unsafe
		return cr
	}
	cr.Verdict = Safe
	cr.Proof = e.prove(r, plans, cuts)
	return cr
}

// admissibleVersions returns the checkpoints usable as the single snapshot for
// this group at candidate r: ancestors of r, complete for the group, inside
// the commit marks when any are given, and generation-monotone.
func (e *Engine) admissibleVersions(r string, gr Group) []string {
	marks := make(map[string]bool, len(gr.CommitMarks))
	for _, m := range gr.CommitMarks {
		marks[m] = true
	}
	var out []string
	for _, v := range e.g.Order {
		if !e.g.Ancestors[r][v] {
			continue
		}
		if len(marks) > 0 && !marks[v] {
			continue
		}
		if e.completeAt(v, gr.Shards) && e.monotoneAt(v, gr.Shards) {
			out = append(out, v)
		}
	}
	return out
}

// materialize returns the newest block for shard on the ancestor chain of v.
// It records every checkpoint consulted.
func (e *Engine) materialize(v, shard string) *Block {
	var best *Block
	for _, a := range e.g.Order {
		if !e.g.Ancestors[v][a] {
			continue
		}
		e.touch(a)
		b := e.idx[a][shard]
		if b == nil {
			continue
		}
		if best == nil || e.g.Epoch[a] > e.g.Epoch[best.Version] {
			best = b
		}
	}
	return best
}

func (e *Engine) completeAt(v string, shards []string) bool {
	for _, s := range shards {
		if e.materialize(v, s) == nil {
			return false
		}
	}
	return true
}

// monotoneAt requires the materialised generation of each shard not to regress
// against any older materialised block on the chain. A block back-filled at an
// old checkpoint with a generation below its descendant is a version mix that
// must not be selected.
func (e *Engine) monotoneAt(v string, shards []string) bool {
	for _, s := range shards {
		cur := e.materialize(v, s)
		if cur == nil {
			return false
		}
		// Find the deepest ancestor strictly older than the block's own
		// checkpoint that still materialises s: it must not outrank cur.
		for _, a := range e.g.Order {
			if !e.g.Ancestors[v][a] || e.g.Epoch[a] >= e.g.Epoch[cur.Version] {
				continue
			}
			if b := e.materialize(a, s); b != nil && b.Gen > cur.Gen {
				return false
			}
		}
	}
	return true
}

// enumerate builds every legal plan: one admissible version per group, all of
// them sharing at least one common ancestor. Different branches are allowed;
// disconnected histories are not. Returns a missing witness only when the
// empty plan is caused by fixed commit marks with no shared ancestor.
func (e *Engine) enumerate(cands [][]string) ([][]GroupRead, *MissingWitness) {
	if len(cands) == 0 {
		return [][]GroupRead{{}}, nil
	}
	var plans [][]GroupRead
	var stack []GroupRead
	var walk func(i int)
	walk = func(i int) {
		if len(plans) >= maxPlans {
			return
		}
		if i == len(cands) {
			if e.shareCommonAncestor(versionsOf(stack)) != "" {
				plans = append(plans, append([]GroupRead(nil), stack...))
			}
			return
		}
		for _, v := range cands[i] {
			stack = append(stack, GroupRead{Group: e.d.Groups[i].ID, Version: v})
			walk(i + 1)
			stack = stack[:len(stack)-1]
		}
	}
	walk(0)
	if len(plans) == 0 {
		return nil, &MissingWitness{
			NoCommonAncestor: true,
			Count:            0,
			Argument:         "the available commit versions for the groups have no common ancestor in any combination, so no legal recovery shares a single history; adding data blocks cannot synthesise a commit mark on a shared version",
		}
	}
	return plans, nil
}

// comparableVersions reports whether all versions share a common ancestor.
// It is true for a single version and for versions on different branches of
// one history.
func (e *Engine) comparableVersions(vs []string) bool {
	return e.shareCommonAncestor(vs) != ""
}

// shareCommonAncestor returns the oldest common ancestor of the versions.
func (e *Engine) shareCommonAncestor(vs []string) string {
	if len(vs) == 0 {
		return ""
	}
	common := make(map[string]bool, len(e.g.Ancestors[vs[0]]))
	for a := range e.g.Ancestors[vs[0]] {
		common[a] = true
	}
	for _, v := range vs[1:] {
		for a := range common {
			if !e.g.Ancestors[v][a] {
				delete(common, a)
			}
		}
	}
	best := ""
	for a := range common {
		if best == "" || e.g.Epoch[a] < e.g.Epoch[best] {
			best = a
		}
	}
	return best
}

func versionsOf(plan []GroupRead) []string {
	out := make([]string, len(plan))
	for i, p := range plan {
		out[i] = p.Version
	}
	return out
}

// maxPlans bounds plan enumeration for malformed inputs.
const maxPlans = 1 << 16

// cuts returns the admissible ledger persistence boundaries.
func (e *Engine) cuts() []int {
	if len(e.d.CrashCuts) > 0 {
		return e.d.CrashCuts
	}
	max := 0
	for _, w := range e.d.Withdrawals {
		if w.Boundary > max {
			max = w.Boundary
		}
	}
	for _, s := range e.shards() {
		for _, m := range e.idx {
			if b := m[s]; b != nil && b.Gen > max {
				max = b.Gen
			}
		}
	}
	return []int{max}
}

func (e *Engine) shards() []string {
	set := make(map[string]bool)
	for _, gr := range e.d.Groups {
		for _, s := range gr.Shards {
			set[s] = true
		}
	}
	var out []string
	for s := range set {
		out = append(out, s)
	}
	sort.Strings(out)
	return out
}

// readsOf returns the snapshot reads for a plan. Reads use the materialised
// blocks of the selected checkpoint; WrittenAt is where the block was actually
// written.
func (e *Engine) readsOf(plan []GroupRead) []Read {
	var out []Read
	for _, g := range plan {
		var gr *Group
		for i := range e.d.Groups {
			if e.d.Groups[i].ID == g.Group {
				gr = &e.d.Groups[i]
				break
			}
		}
		if gr == nil {
			continue
		}
		for _, s := range gr.Shards {
			b := e.materialize(g.Version, s)
			if b == nil {
				continue
			}
			out = append(out, Read{
				Group: g.Group, Version: g.Version, Shard: s,
				WrittenAt: b.Version, Digest: b.Digest, Gen: b.Gen,
			})
		}
	}
	return out
}

// effectiveBoundary returns the oldest ledger snapshot still recoverable at
// crash cut cut. Snapshots are monotonically ordered by their persisted
// generation, and the oldest recoverable one is the lower cut. That snapshot
// knows exactly the retirements with boundary <= eff, so eff is also the
// strongest retirement generation in force.
func effectiveBoundary(cuts []int) int {
	if len(cuts) == 0 {
		return 0
	}
	min := cuts[0]
	for _, c := range cuts[1:] {
		if c < min {
			min = c
		}
	}
	return min
}

// checkPlan returns a witness if the plan resurrects a member under the ledger
// snapshot recoverable at crash cut c. The snapshot knows the retirements with
// boundary <= c, and every such retirement is in force.
func (e *Engine) checkPlan(plan []GroupRead, c int) *UnsafeWitness {
	reads := e.readsOf(plan)
	if len(reads) == 0 {
		return nil
	}
	for _, rd := range reads {
		b := e.idx[rd.WrittenAt][rd.Shard]
		if b == nil {
			continue
		}
		for _, w := range e.d.Withdrawals {
			if w.Boundary > c {
				continue // not durably persisted in this ledger snapshot
			}
			if !covered(w, b, rd.Shard) {
				continue
			}
			if rd.Gen > w.Boundary {
				continue // re-created in a newer generation
			}
			return &UnsafeWitness{
				Sequence:  e.sequenceWithFirst(plan, rd),
				PrefixLen: 1,
				Plan:      append([]GroupRead(nil), plan...),
				Cut:       c,
				Offender:  rd,
				Retire:    w,
				Effective: c,
				Argument: fmt.Sprintf(
					"ledger snapshot at cut %d knows the retirement of %q at boundary %d; reading %s/%s at generation %d from %s resurrects it, because generation %d is not newer than the boundary",
					c, w.Member, w.Boundary, rd.Group, rd.Shard, rd.Gen, rd.WrittenAt, rd.Gen),
			}
		}
	}
	return nil
}

// sequenceWithFirst lists the offending group's read first, then the rest of
// the plan. PrefixLen 1 is the shortest unsafe prefix.
func (e *Engine) sequenceWithFirst(plan []GroupRead, offender Read) []Read {
	out := []Read{offender}
	for _, g := range plan {
		if g.Group == offender.Group && g.Version == offender.Version {
			continue
		}
		out = append(out, Read{Group: g.Group, Version: g.Version})
	}
	return out
}

func betterUnsafe(a, b *UnsafeWitness) bool {
	if a.PrefixLen != b.PrefixLen {
		return a.PrefixLen < b.PrefixLen
	}
	if a.Cut != b.Cut {
		return a.Cut < b.Cut
	}
	return a.Offender.Shard < b.Offender.Shard
}

// prove builds the safe certificate. A plan is safe when, for every crash
// cut, every read is either uncovered by any retirement known at that cut or
// has a generation strictly newer than every covering retirement's boundary.
func (e *Engine) prove(r string, plans [][]GroupRead, cuts []int) *Proof {
	p := &Proof{CheckedPlans: len(plans), CheckedCuts: cuts}

	type key struct{ written, shard, digest string }
	seen := make(map[key]bool)
	for _, plan := range plans {
		for _, rd := range e.readsOf(plan) {
			k := key{rd.WrittenAt, rd.Shard, rd.Digest}
			if seen[k] {
				continue
			}
			seen[k] = true
			ev := BlockEvidence{
				Version: rd.Version, Written: rd.WrittenAt, Shard: rd.Shard,
				Digest: rd.Digest, Gen: rd.Gen,
			}
			b := e.idx[rd.WrittenAt][rd.Shard]
			// Track the strongest covering retirement over every cut.
			strongest := -1
			coveredAny := false
			safe := true
			for _, c := range cuts {
				for _, w := range e.d.Withdrawals {
					if w.Boundary > c || !covered(w, b, rd.Shard) {
						continue
					}
					coveredAny = true
					if w.Boundary > strongest {
						strongest = w.Boundary
					}
					if rd.Gen <= w.Boundary {
						safe = false
					}
				}
			}
			ev.Covers = coveredAny
			ev.Boundary = strongest
			switch {
			case !coveredAny:
				ev.Verdict = "no retirement is in force for this shard at any recoverable ledger snapshot"
			case safe:
				ev.Verdict = "generation exceeds every covering retirement boundary: re-created in a new generation"
			default:
				ev.Verdict = "UNEXPECTED resurrection"
			}
			ev.Detail = fmt.Sprintf("strongest covering boundary %d, read generation %d, cuts %v", strongest, rd.Gen, cuts)
			p.Evidence = append(p.Evidence, ev)
		}
	}
	for _, plan := range plans {
		if sh := e.shareCommonAncestor(versionsOf(plan)); sh != "" {
			p.SharedPoints = append(p.SharedPoints, sh)
		}
	}
	p.SharedPoints = dedupe(p.SharedPoints)
	sort.Strings(p.SharedPoints)
	p.Argument = fmt.Sprintf(
		"enumerated %d structurally legal recover%s at %s across ledger cuts %v; every read block is in force-compatible with every recoverable ledger snapshot: it is either uncovered by any retirement known at any cut, or has a generation newer than the strongest covering retirement boundary, so no legal recovery resurrects a retired member",
		len(plans), plural(len(plans), "y", "ies"), r, cuts)
	return p
}

func dedupe(in []string) []string {
	seen := make(map[string]bool, len(in))
	var out []string
	for _, s := range in {
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	return out
}

func plural(n int, one, many string) string {
	if n == 1 {
		return one
	}
	return many
}

// option is a checkpoint a group could be completed at, plus the blocks that
// would have to be added there.
type option struct {
	version string
	missing []MissingBlock
}

// missingWitness computes the smallest block set whose addition makes some
// structurally legal plan exist. For each group it considers the comparable
// checkpoints it could be completed at (respecting commit marks) and adds one
// block per absent shard at that checkpoint.
func (e *Engine) missingWitness(r string, cands [][]string) *MissingWitness {
	options := make([][]option, len(e.d.Groups))
	for i, gr := range e.d.Groups {
		marks := make(map[string]bool, len(gr.CommitMarks))
		for _, m := range gr.CommitMarks {
			marks[m] = true
		}
		if len(cands[i]) > 0 {
			for _, v := range cands[i] {
				options[i] = append(options[i], option{version: v})
			}
			continue
		}
		for _, v := range e.g.Order {
			if !e.g.Ancestors[r][v] {
				continue
			}
			if len(marks) > 0 && !marks[v] {
				continue
			}
			// A choice is only viable if the group's blocks can be made
			// generation-monotone. Blocks we add are new, so monotonicity of
			// existing materialised shards is the only constraint.
			var miss []MissingBlock
			bad := false
			for _, s := range gr.Shards {
				if b := e.materialize(v, s); b == nil {
					miss = append(miss, MissingBlock{Version: v, Shard: s, Group: gr.ID})
				} else if !e.monotoneAt(v, []string{s}) {
					bad = true
				}
			}
			if bad {
				continue
			}
			options[i] = append(options[i], option{version: v, missing: miss})
		}
		if len(options[i]) == 0 {
			if len(marks) > 0 {
				return &MissingWitness{
					BrokenGroup: gr.ID,
					Count:       0,
					Argument: fmt.Sprintf(
						"group %q is pinned to commit marks %v, none of which is a checkpoint below %s; adding shard blocks cannot synthesise a commit mark, so this point can never be completed",
						gr.ID, gr.CommitMarks, r),
				}
			}
			return &MissingWitness{
				BrokenGroup: gr.ID,
				Count:       0,
				Argument:    fmt.Sprintf("group %q has no checkpoint below %s that can be completed", gr.ID, r),
			}
		}
	}

	best := &MissingWitness{NoCommonAncestor: true}
	bestCount := 1 << 30
	var walk func(i, total int, chosen []option)
	walk = func(i, total int, chosen []option) {
		if total > bestCount {
			return
		}
		if i == len(options) {
			vs := make([]string, len(chosen))
			for j := range chosen {
				vs[j] = chosen[j].version
			}
			if !e.comparableVersions(vs) {
				return
			}
			if total < bestCount || (total == bestCount && lexLess(chosen, best)) {
				bestCount = total
				w := &MissingWitness{Count: total}
				for _, o := range chosen {
					w.Missing = append(w.Missing, o.missing...)
				}
				for j, o := range chosen {
					w.Plan = append(w.Plan, GroupRead{Group: e.d.Groups[j].ID, Version: o.version})
				}
				w.Argument = fmt.Sprintf(
					"smallest completion: adding %d block(s) at %s makes every transaction group complete on versions sharing a common ancestor",
					total, joinVersions(chosen))
				best = w
			}
			return
		}
		for _, o := range options[i] {
			walk(i+1, total+len(o.missing), append(chosen, o))
		}
	}
	walk(0, 0, nil)
	return best
}

func joinVersions(chosen []option) string {
	vs := make([]string, len(chosen))
	for i := range chosen {
		vs[i] = chosen[i].version
	}
	return strings.Join(vs, ", ")
}

func lexLess(chosen []option, best *MissingWitness) bool {
	if len(best.Plan) == 0 {
		return true
	}
	for i := range chosen {
		if i >= len(best.Plan) {
			return true
		}
		if chosen[i].version != best.Plan[i].Version {
			return chosen[i].version < best.Plan[i].Version
		}
	}
	return false
}

// covered reports whether a withdrawal retires the block.
func covered(w Withdrawal, b *Block, shard string) bool {
	if len(w.Targets) > 0 {
		for _, t := range w.Targets {
			if matches(w.Scope, t, shard) || matches(w.Scope, t, b.Member) {
				return true
			}
		}
		return false
	}
	return matches(w.Scope, w.Member, shard) || matches(w.Scope, w.Member, b.Member)
}

// matches implements scope. subtree covers the member itself and every nested
// sub-path (the deletion lower bound); member covers exactly that path;
// global covers everything.
func matches(scope Scope, member, path string) bool {
	switch scope {
	case ScopeGlobal:
		return true
	case ScopeMember:
		return path == member
	case ScopeSubtree:
		return path == member || strings.HasPrefix(path, member+"/")
	default:
		return false
	}
}
