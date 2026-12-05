package verifier_test

import (
	"fmt"
	"reflect"
	"sort"
	"strings"
	"testing"

	"example.invalid/annot-47758/internal/verifier"
)

// ---------------------------------------------------------------------------
// Helpers to build datasets.
// ---------------------------------------------------------------------------

type v = verifier.Version
type blk = verifier.Block
type grp = verifier.Group
type wd = verifier.Withdrawal

func ds(versions []v, blocks []blk, groups []grp, withdraws []wd, cuts []int) *verifier.Dataset {
	return &verifier.Dataset{
		Versions: versions, Blocks: blocks, Groups: groups,
		Withdrawals: withdraws, CrashCuts: cuts,
	}
}

// vv is a compact version constructor: vv("a","p") or vv("p").
func vv(id string, parents ...string) v { return v{ID: id, Parents: parents} }

func b(version, shard string, gen int) blk {
	return blk{Version: version, Shard: shard, Member: shard, Digest: fmt.Sprintf("%s@%d", shard, gen), Gen: gen}
}

func bm(version, shard, member string, gen int) blk {
	return blk{Version: version, Shard: shard, Member: member, Digest: fmt.Sprintf("%s@%d", shard, gen), Gen: gen}
}

func group(id string, shards ...string) grp { return grp{ID: id, Shards: shards} }

func retire(member string, boundary int) wd {
	return wd{Member: member, Boundary: boundary, Scope: verifier.ScopeSubtree}
}

func retireScope(member string, boundary int, scope verifier.Scope) wd {
	return wd{Member: member, Boundary: boundary, Scope: scope}
}

func mustAnalyze(t *testing.T, d *verifier.Dataset) *verifier.Report {
	t.Helper()
	e, err := verifier.NewEngine(d)
	if err != nil {
		t.Fatalf("NewEngine: %v", err)
	}
	return e.Analyze()
}

func findCand(t *testing.T, rep *verifier.Report, point string) verifier.CandidateReport {
	t.Helper()
	for _, c := range rep.Candidates {
		if c.Point == point {
			return c
		}
	}
	t.Fatalf("candidate %q not in report", point)
	return verifier.CandidateReport{}
}

// ---------------------------------------------------------------------------
// Independent brute-force oracle.
//
// Reimplements the rules directly and naively, with no reuse of engine code,
// so the two can disagree.
// ---------------------------------------------------------------------------

type oracle struct {
	versions []string
	closed   map[string][]string // version -> ancestors incl self
	blocks   map[string]map[string]blk
	groups   []grp
	retires  []wd
	cuts     []int
}

func newOracle(d *verifier.Dataset) *oracle {
	o := &oracle{
		closed: map[string][]string{},
		blocks: map[string]map[string]blk{},
		groups: d.Groups, retires: d.Withdrawals, cuts: d.CrashCuts,
	}
	parent := map[string][]string{}
	for _, v := range d.Versions {
		o.versions = append(o.versions, v.ID)
		parent[v.ID] = v.Parents
	}
	// closure computed by repeated relaxation; small inputs only.
	for _, id := range o.versions {
		seen := map[string]bool{}
		var visit func(string)
		visit = func(x string) {
			if seen[x] {
				return
			}
			seen[x] = true
			for _, p := range parent[x] {
				visit(p)
			}
		}
		visit(id)
		for k := range seen {
			o.closed[id] = append(o.closed[id], k)
		}
	}
	for _, bl := range d.Blocks {
		if o.blocks[bl.Version] == nil {
			o.blocks[bl.Version] = map[string]blk{}
		}
		if bl.Member == "" {
			bl.Member = bl.Shard
		}
		o.blocks[bl.Version][bl.Shard] = bl
	}
	if len(o.cuts) == 0 {
		maxg := 0
		for _, w := range d.Withdrawals {
			if w.Boundary > maxg {
				maxg = w.Boundary
			}
		}
		for _, m := range o.blocks {
			for _, bl := range m {
				if bl.Gen > maxg {
					maxg = bl.Gen
				}
			}
		}
		o.cuts = []int{maxg}
	}
	sort.Strings(o.versions)
	return o
}

func (o *oracle) member(b blk) string {
	if b.Member != "" {
		return b.Member
	}
	return b.Shard
}

func (o *oracle) match(scope verifier.Scope, member, path string) bool {
	switch scope {
	case verifier.ScopeGlobal:
		return true
	case verifier.ScopeMember:
		return path == member
	default:
		return path == member || strings.HasPrefix(path, member+"/")
	}
}

func (o *oracle) covered(w wd, b blk, shard string) bool {
	if len(w.Targets) > 0 {
		for _, t := range w.Targets {
			if o.match(w.Scope, t, shard) || o.match(w.Scope, t, o.member(b)) {
				return true
			}
		}
		return false
	}
	return o.match(w.Scope, w.Member, shard) || o.match(w.Scope, w.Member, o.member(b))
}

// materialise returns the block with the highest writer rank on the closure.
func (o *oracle) materialise(version, shard string, rank map[string]int) (blk, bool) {
	var best blk
	found := false
	for _, a := range o.closed[version] {
		if bl, ok := o.blocks[a][shard]; ok {
			if !found || rank[a] > rank[best.Version] {
				best, found = bl, true
			}
		}
	}
	return best, found
}

// completeVersions returns checkpoints under r at which every shard of g is
// materialised and generation-monotone.
func (o *oracle) completeVersions(r string, g grp, rank map[string]int) []string {
	var out []string
	for _, v := range o.versions {
		inClosure := false
		for _, a := range o.closed[r] {
			if a == v {
				inClosure = true
				break
			}
		}
		if !inClosure {
			continue
		}
		pinned := len(g.CommitMarks) > 0
		if pinned {
			ok := false
			for _, m := range g.CommitMarks {
				if m == v {
					ok = true
				}
			}
			if !ok {
				continue
			}
		}
		good := true
		for _, s := range g.Shards {
			bl, ok := o.materialise(v, s, rank)
			if !ok {
				good = false
				break
			}
			// monotone: no older materialised block on the chain may exceed it
			for _, a := range o.closed[v] {
				if rank[a] >= rank[bl.Version] {
					continue
				}
				if older, ok := o.materialise(a, s, rank); ok && older.Gen > bl.Gen {
					good = false
					break
				}
			}
			if !good {
				break
			}
		}
		if good {
			out = append(out, v)
		}
	}
	return out
}

func (o *oracle) commonAncestor(vs []string) bool {
	if len(vs) <= 1 {
		return true
	}
	for _, a := range o.closed[vs[0]] {
		all := true
		for _, v := range vs[1:] {
			has := false
			for _, c := range o.closed[v] {
				if c == a {
					has = true
					break
				}
			}
			if !has {
				all = false
				break
			}
		}
		if all {
			return true
		}
	}
	return false
}

func (o *oracle) plans(r string, rank map[string]int) [][]string {
	perGroup := make([][]string, len(o.groups))
	empty := false
	for i, g := range o.groups {
		perGroup[i] = o.completeVersions(r, g, rank)
		if len(perGroup[i]) == 0 {
			empty = true
		}
	}
	if empty || len(o.groups) == 0 {
		return nil
	}
	var out [][]string
	var stack []string
	var walk func(i int)
	walk = func(i int) {
		if i == len(perGroup) {
			if o.commonAncestor(stack) {
				out = append(out, append([]string(nil), stack...))
			}
			return
		}
		for _, v := range perGroup[i] {
			stack = append(stack, v)
			walk(i + 1)
			stack = stack[:len(stack)-1]
		}
	}
	walk(0)
	return out
}

// readsOf converts a plan into reads.
func (o *oracle) readsOf(plan []string, rank map[string]int) []verifier.Read {
	var out []verifier.Read
	for i, g := range o.groups {
		v := plan[i]
		for _, s := range g.Shards {
			bl, _ := o.materialise(v, s, rank)
			out = append(out, verifier.Read{
				Group: g.ID, Version: v, Shard: s, WrittenAt: bl.Version,
				Digest: bl.Digest, Gen: bl.Gen,
			})
		}
	}
	return out
}

func (o *oracle) unsafeCut(plan []string, rank map[string]int) (verifier.Read, wd, int, bool) {
	reads := o.readsOf(plan, rank)
	for _, c := range o.cuts {
		for _, rd := range reads {
			bl := o.blocks[rd.WrittenAt][rd.Shard]
			for _, w := range o.retires {
				if w.Boundary > c || !o.covered(w, bl, rd.Shard) {
					continue
				}
				if rd.Gen <= w.Boundary {
					return rd, w, c, true
				}
			}
		}
	}
	return verifier.Read{}, wd{}, 0, false
}

func (o *oracle) verdict(r string, rank map[string]int) (verifier.Verdict, int) {
	plans := o.plans(r, rank)
	if len(plans) == 0 {
		return verifier.Incomplete, 0
	}
	for _, p := range plans {
		if _, _, _, unsafe := o.unsafeCut(p, rank); unsafe {
			return verifier.Unsafe, len(plans)
		}
	}
	return verifier.Safe, len(plans)
}

// rankOf computes the writer rank: the index of each version in a Kahn
// topological order whose ready set is taken lexicographically. This is an
// independent reimplementation of the rule the engine documents; the two must
// agree on every ancestor-chain "newest writer" comparison.
func rankOf(o *oracle) map[string]int {
	parent := map[string][]string{}
	for _, id := range o.versions {
		parent[id] = parentsOf(o, id)
	}
	children := map[string][]string{}
	indeg := map[string]int{}
	for _, id := range o.versions {
		indeg[id] = len(parent[id])
		for _, p := range parent[id] {
			children[p] = append(children[p], id)
		}
	}
	var ready []string
	for _, id := range o.versions {
		if indeg[id] == 0 {
			ready = append(ready, id)
		}
	}
	sort.Strings(ready)
	rank := map[string]int{}
	step := 0
	for len(ready) > 0 {
		cur := ready[0]
		ready = ready[1:]
		rank[cur] = step
		step++
		for _, ch := range children[cur] {
			indeg[ch]--
			if indeg[ch] == 0 {
				ready = append(ready, ch)
				sort.Strings(ready)
			}
		}
	}
	return rank
}

func parentsOf(o *oracle, id string) []string {
	// A parent is a strict ancestor with no intermediate ancestor between it
	// and id.
	var out []string
	for _, a := range o.closed[id] {
		if a == id {
			continue
		}
		direct := true
		for _, z := range o.closed[id] {
			if z == id || z == a {
				continue
			}
			if o.ancestor(z, a) {
				direct = false
				break
			}
		}
		if direct {
			out = append(out, a)
		}
	}
	return out
}

func (o *oracle) ancestor(desc, anc string) bool {
	for _, a := range o.closed[desc] {
		if a == anc {
			return true
		}
	}
	return false
}

// evidenceHolds checks one safe-proof row against the oracle: the read's
// block, and that every retirement covering it across every cut is escaped by
// a strictly newer generation.
func (o *oracle) evidenceHolds(ev verifier.BlockEvidence) bool {
	bl, ok := o.blocks[ev.Written][ev.Shard]
	if !ok {
		return false
	}
	if bl.Digest != ev.Digest || bl.Gen != ev.Gen {
		return false
	}
	for _, c := range o.cuts {
		for _, w := range o.retires {
			if w.Boundary > c || !o.covered(w, bl, ev.Shard) {
				continue
			}
			if bl.Gen <= w.Boundary {
				return false
			}
		}
	}
	return true
}

// ---------------------------------------------------------------------------
// Differential fuzz over generated small datasets.
// ---------------------------------------------------------------------------

func TestDifferentialSmallGraphs(t *testing.T) {
	rng := newRNG(20261206)
	checked := 0
	for iter := 0; iter < 4000; iter++ {
		d := genDataset(rng)
		e, err := verifier.NewEngine(d)
		if err != nil {
			// conflicting duplicate blocks are a legitimate parse error;
			// the generator never emits them, so surface it.
			t.Fatalf("iter %d: NewEngine: %v\n%+v", iter, err, d)
		}
		rep := e.Analyze()
		o := newOracle(d)
		rank := rankOf(o)
		for _, cr := range rep.Candidates {
			want, plans := o.verdict(cr.Point, rank)
			if cr.Verdict != want {
				t.Fatalf("iter %d point %s: engine=%s oracle=%s (plans=%d)\ndataset=%+v",
					iter, cr.Point, cr.Verdict, want, plans, d)
			}
			switch cr.Verdict {
			case verifier.Unsafe:
				// The witness must be a real resurrection sequence.
				w := cr.UnsafeWit
				if w.PrefixLen != 1 {
					t.Fatalf("iter %d point %s: prefixLen=%d want 1", iter, cr.Point, w.PrefixLen)
				}
				if w.Offender.Group == "" || w.Offender.Version == "" || w.Offender.Shard == "" {
					t.Fatalf("iter %d point %s: offender not self-consistent: %+v", iter, cr.Point, w.Offender)
				}
				if !o.checkWitness(w) {
					t.Fatalf("iter %d point %s: unsafe witness does not reproduce: %+v", iter, cr.Point, w)
				}
			case verifier.Safe:
				if cr.Proof == nil || len(cr.Proof.Evidence) == 0 {
					t.Fatalf("iter %d point %s: safe with no proof evidence", iter, cr.Point)
				}
				if cr.Proof.CheckedPlans != plans {
					t.Fatalf("iter %d point %s: proof checked %d plans, oracle enumerated %d",
						iter, cr.Point, cr.Proof.CheckedPlans, plans)
				}
				for _, ev := range cr.Proof.Evidence {
					if strings.Contains(ev.Verdict, "UNEXPECTED") {
						t.Fatalf("iter %d point %s: safe proof contains unexpected evidence: %+v", iter, cr.Point, ev)
					}
					// Independently recompute this evidence row from the oracle.
					if !o.evidenceHolds(ev) {
						t.Fatalf("iter %d point %s: proof row not reproducible: %+v", iter, cr.Point, ev)
					}
				}
			case verifier.Incomplete:
				if cr.MissingWit == nil {
					t.Fatalf("iter %d point %s: incomplete with no witness", iter, cr.Point)
				}
				// An incomplete witness must be genuinely capable of making the
				// point recoverable: applying its blocks turns the point safe or
				// unsafe, never still incomplete.
				d2 := applyMissing(d, cr.MissingWit.Missing)
				if cr.Verdict == verifier.Incomplete && cr.MissingWit.Count > 0 {
					e2, err := verifier.NewEngine(d2)
					if err != nil {
						t.Fatalf("iter %d: NewEngine on completion: %v", iter, err)
					}
					if after := findCand(t, e2.Analyze(), cr.Point); after.Verdict == verifier.Incomplete {
						t.Fatalf("iter %d point %s: completing with witness still leaves it incomplete\ndataset=%+v\nmissing=%+v",
							iter, cr.Point, d, cr.MissingWit.Missing)
					}
				}
			}
			checked++
		}
	}
	t.Logf("differential checks: %d candidates", checked)
}

// checkWitness verifies that the unsafe witness's plan reaches the offender
// and that the offender really is covered at a generation <= boundary under
// the claimed cut.
func (o *oracle) checkWitness(w *verifier.UnsafeWitness) bool {
	// Every group in the plan must be named.
	if len(w.Plan) != len(o.groups) {
		return false
	}
	for i, g := range o.groups {
		if w.Plan[i].Group != g.ID {
			return false
		}
	}
	bl, ok := o.blocks[w.Offender.WrittenAt][w.Offender.Shard]
	if !ok {
		return false
	}
	if !o.covered(w.Retire, bl, w.Offender.Shard) {
		return false
	}
	if w.Retire.Boundary > w.Cut {
		return false
	}
	return w.Offender.Gen <= w.Retire.Boundary
}

func applyMissing(d *verifier.Dataset, miss []verifier.MissingBlock) *verifier.Dataset {
	out := *d
	out.Blocks = append([]blk(nil), d.Blocks...)
	for _, m := range miss {
		out.Blocks = append(out.Blocks, blk{
			Version: m.Version, Shard: m.Shard, Member: m.Shard,
			Digest: m.Shard + "+added", Gen: 1,
		})
	}
	return &out
}

// ---------------------------------------------------------------------------
// Dataset generator (the "small branch ledger").
// ---------------------------------------------------------------------------

type rng struct{ s uint64 }

func newRNG(seed uint64) *rng { return &rng{s: seed} }

func (r *rng) next() uint64 {
	// xorshift64*
	r.s ^= r.s >> 12
	r.s ^= r.s << 25
	r.s ^= r.s >> 27
	return r.s * 2685821657736338717
}

func (r *rng) intn(n int) int { return int(r.next() % uint64(n)) }

func (r *rng) chance(pct int) bool { return r.intn(100) < pct }

func genDataset(r *rng) *verifier.Dataset {
	// 2..5 checkpoints with a small fork/merge topology.
	n := 2 + r.intn(4)
	ids := []string{"p", "a", "b", "c", "d", "e"[:1+0]}
	_ = ids
	names := []string{"p", "a", "b", "c", "d", "m"}
	vers := []v{v{ID: names[0]}}
	for i := 1; i < n; i++ {
		var parents []string
		// usually the previous checkpoint; sometimes an older one (fork)
		j := i - 1
		if i >= 2 && r.chance(40) {
			j = r.intn(i)
		}
		parents = append(parents, names[j])
		// occasional merge of two distinct parents
		if i >= 3 && r.chance(25) {
			k := r.intn(i)
			if names[k] != names[j] {
				parents = append(parents, names[k])
			}
		}
		vers = append(vers, v{ID: names[i], Parents: parents})
	}

	shardNames := []string{"x", "y", "z"}
	// Blocks: each checkpoint writes 0..2 shards, generations 1..3.
	var bl []blk
	for _, ver := range vers {
		for _, s := range shardNames {
			if r.chance(45) {
				bl = append(bl, b(ver.ID, s, 1+r.intn(3)))
			}
		}
	}

	// 1..2 groups over a subset of shards.
	var groups []grp
	ng := 1 + r.intn(2)
	for i := 0; i < ng; i++ {
		var sh []string
		for _, s := range shardNames {
			if r.chance(55) {
				sh = append(sh, s)
			}
		}
		if len(sh) == 0 {
			sh = append(sh, shardNames[r.intn(len(shardNames))])
		}
		g := grp{ID: fmt.Sprintf("g%d", i), Shards: sh}
		// Sometimes pin commit marks.
		if r.chance(20) {
			for _, ver := range vers {
				if r.chance(30) {
					g.CommitMarks = append(g.CommitMarks, ver.ID)
				}
			}
			if len(g.CommitMarks) == 0 {
				g.CommitMarks = nil
			}
		}
		groups = append(groups, g)
	}

	// 0..3 retirements, possibly nested member paths.
	var ret []wd
	nr := r.intn(4)
	for i := 0; i < nr; i++ {
		scope := verifier.ScopeSubtree
		switch r.intn(3) {
		case 1:
			scope = verifier.ScopeMember
		case 2:
			scope = verifier.ScopeGlobal
		}
		member := shardNames[r.intn(len(shardNames))]
		if r.chance(25) {
			member = member + "/" + shardNames[r.intn(len(shardNames))]
		}
		ret = append(ret, retireScope(member, 1+r.intn(3), scope))
	}

	// Crash cuts.
	var cuts []int
	switch r.intn(3) {
	case 0:
		// none: full persistence
	case 1:
		cuts = []int{r.intn(4)}
	default:
		cuts = []int{r.intn(4), r.intn(4)}
	}

	return ds(vers, bl, groups, ret, cuts)
}

// ---------------------------------------------------------------------------
// Differential incremental: add one block, compare the incremental API's
// output against a full re-analysis on the extended dataset.
// ---------------------------------------------------------------------------

func TestIncrementalDifferential(t *testing.T) {
	rng := newRNG(777)
	for iter := 0; iter < 800; iter++ {
		d := genDataset(rng)
		e, err := verifier.NewEngine(d)
		if err != nil {
			t.Fatalf("iter %d: %v", iter, err)
		}
		base := e.Analyze()

		// Pick an add that does not collide with an existing (version,shard)
		// having a different payload.
		version := d.Versions[rng.intn(len(d.Versions))].ID
		shard := []string{"x", "y", "z", "w"}[rng.intn(4)]
		add := b(version, shard, 1+rng.intn(3))

		nd := *d
		nd.Blocks = append([]blk(nil), d.Blocks...)
		nd.Blocks = append(nd.Blocks, add)
		e2, err := verifier.NewEngine(&nd)
		if err != nil {
			// Conflicting duplicate payload is a legitimate rejection; the
			// oracle cannot see such data, so just skip.
			continue
		}
		_ = e2.Analyze() // exercise the full re-run path in the engine
		ir, err := e.Incremental(base, add)
		if err != nil {
			t.Fatalf("iter %d Incremental: %v", iter, err)
		}
		if !ir.Match {
			t.Fatalf("iter %d: incremental does not match full re-run\ndataset=%+v\nadd=%+v",
				iter, d, add)
		}
		// Cross-check every incremental verdict against a fresh oracle.
		o := newOracle(&nd)
		rank := rankOf(o)
		for _, c := range ir.Incremental.Candidates {
			want, _ := o.verdict(c.Point, rank)
			if c.Verdict != want {
				t.Fatalf("iter %d point %s: incremental=%s oracle=%s\ndataset=%+v\nadd=%+v",
					iter, c.Point, c.Verdict, want, nd, add)
			}
		}
		// Observability: no touched checkpoint outside the ancestor closure.
		if ir.UnrelatedVisited {
			t.Fatalf("iter %d: unrelated visited: %v", iter, ir.UnrelatedDetail)
		}
	}
}

// ---------------------------------------------------------------------------
// Focused regression tests.
// ---------------------------------------------------------------------------

// A complete group on one branch and a later retirement: safe, with proof.
func TestSafeAfterProperWithdrawal(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{b("a", "x", 2), b("a", "y", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("x", 1)}, // retirement at gen 1; recovery reads gen 2
		[]int{1, 2},
	)
	rep := mustAnalyze(t, d)
	c := findCand(t, rep, "a")
	if c.Verdict != verifier.Safe {
		t.Fatalf("want safe, got %s (%+v)", c.Verdict, c)
	}
	if len(c.Proof.Evidence) != 2 {
		t.Fatalf("want 2 evidence rows, got %d", len(c.Proof.Evidence))
	}
}

// The block is old enough that a persisted retirement covers it: unsafe.
func TestUnsafeStaleBlock(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{b("a", "x", 1), b("a", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("x", 2)},
		[]int{2},
	)
	rep := mustAnalyze(t, d)
	c := findCand(t, rep, "a")
	if c.Verdict != verifier.Unsafe {
		t.Fatalf("want unsafe, got %s", c.Verdict)
	}
	if c.UnsafeWit.PrefixLen != 1 || c.UnsafeWit.Offender.Shard != "x" || c.UnsafeWit.Offender.Gen != 1 {
		t.Fatalf("bad shortest witness: %+v", c.UnsafeWit)
	}
	if len(c.UnsafeWit.Sequence) == 0 || c.UnsafeWit.Sequence[0].Shard != "x" {
		t.Fatalf("sequence does not start with the offender: %+v", c.UnsafeWit.Sequence)
	}
}

// A crash cut below the retirement boundary hides the record: the naive
// interpretation "safe" is wrong, because the oldest recoverable ledger is
// cut=1 and the record at boundary 2 is not in it -- but cut=2 is also
// recoverable and *does* know it, so the point is unsafe.
func TestHalfWrittenLedgerIsUnsafe(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{b("a", "x", 1), b("a", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("x", 2)},
		[]int{1, 2, 3}, // cut 1 loses the record; cuts 2,3 keep it
	)
	c := findCand(t, mustAnalyze(t, d), "a")
	if c.Verdict != verifier.Unsafe {
		t.Fatalf("want unsafe (a recoverable ledger knows the retirement), got %s", c.Verdict)
	}
	if c.UnsafeWit.Cut != 2 {
		t.Fatalf("minimal unsafe cut should be 2, got %d", c.UnsafeWit.Cut)
	}
}

// Re-creation at a newer generation is legal even though the member was
// retired (the delete lower bound does not swallow new generations).
func TestRecreateNewGeneration(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "a")},
		[]blk{b("a", "x", 1), b("b", "x", 3), b("b", "y", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("x", 2)},
		[]int{2},
	)
	c := findCand(t, mustAnalyze(t, d), "b")
	if c.Verdict != verifier.Safe {
		t.Fatalf("fresh generation must be safe, got %s (%+v)", c.Verdict, c)
	}
}

// Recreating at the boundary generation is not "newer": unsafe.
func TestRecreateAtBoundaryUnsafe(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("b", "p")},
		[]blk{b("b", "x", 2), b("b", "y", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("x", 2)},
		[]int{2},
	)
	c := findCand(t, mustAnalyze(t, d), "b")
	if c.Verdict != verifier.Unsafe {
		t.Fatalf("gen == boundary must be unsafe, got %s", c.Verdict)
	}
}

// A nested member path: deleting "m" covers "m/x" (subtree lower bound).
func TestSubtreeCoversChildren(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{bm("a", "m/x", "m/x", 1), b("a", "y", 1)},
		[]grp{group("tx", "m/x", "y")},
		[]wd{retire("m", 1)},
		[]int{1},
	)
	c := findCand(t, mustAnalyze(t, d), "a")
	if c.Verdict != verifier.Unsafe {
		t.Fatalf("subtree deletion must cover m/x, got %s", c.Verdict)
	}
}

// Exact-member scope does NOT cover the child.
func TestMemberScopeDoesNotCoverChild(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{bm("a", "m/x", "m/x", 1), b("a", "y", 1)},
		[]grp{group("tx", "m/x", "y")},
		[]wd{retireScope("m", 1, verifier.ScopeMember)},
		[]int{1},
	)
	c := findCand(t, mustAnalyze(t, d), "a")
	if c.Verdict != verifier.Safe {
		t.Fatalf("exact-member deletion must not cover m/x, got %s", c.Verdict)
	}
}

// Version mixing inside one group: the split block layout means no single
// checkpoint is complete, hence incomplete, and the missing witness is one
// block.
func TestVersionMixIncomplete(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "p")},
		[]blk{b("a", "x", 2), b("b", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{},
		[]int{},
	)
	for point, want := range map[string]int{"p": 2, "a": 1, "b": 1} {
		c := findCand(t, mustAnalyze(t, d), point)
		if c.Verdict != verifier.Incomplete {
			t.Fatalf("%s: want incomplete, got %s", point, c.Verdict)
		}
		if c.MissingWit == nil || c.MissingWit.Count != want {
			t.Fatalf("%s: want a %d-block witness, got %+v", point, want, c.MissingWit)
		}
	}
}

// Two groups on sibling branches, recovered at their merge: the common
// ancestor p makes the plan legal, so recovery may draw different groups from
// different branches. Exercised at the merge point m (whose ancestor closure
// includes both branches).
func TestDifferentBranchesShareAncestor(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "p"), vv("m", "a", "b")},
		[]blk{b("a", "x", 1), b("b", "y", 1)},
		[]grp{group("gx", "x"), group("gy", "y")},
		[]wd{},
		[]int{},
	)
	c := findCand(t, mustAnalyze(t, d), "m")
	if c.Verdict != verifier.Safe {
		t.Fatalf("sibling-branch recovery at merge must be safe, got %s (%+v)", c.Verdict, c)
	}
	// At a alone, branch b is not in a's history, so gy is uncompletable.
	if c := findCand(t, mustAnalyze(t, d), "a"); c.Verdict != verifier.Incomplete {
		t.Fatalf("point a should be incomplete (b is not in its history), got %s", c.Verdict)
	}
}

// Two groups only available on disconnected histories (two separate roots):
// incomplete, and adding data cannot help.
func TestDisconnectedHistoriesIncomplete(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("q"), vv("a", "p"), vv("b", "q")},
		[]blk{b("a", "x", 1), b("b", "y", 1)},
		[]grp{group("gx", "x"), group("gy", "y")},
		[]wd{},
		[]int{},
	)
	// Candidate a only has a below it, so group gy is not complete.
	c := findCand(t, mustAnalyze(t, d), "a")
	if c.Verdict != verifier.Incomplete {
		t.Fatalf("want incomplete, got %s", c.Verdict)
	}
	if c.MissingWit.NoCommonAncestor {
		t.Fatalf("a single branch is a valid completion; got noCommonAncestor witness %+v", c.MissingWit)
	}
}

// Generation regression along the chain: a back-filled old checkpoint carrying
// a larger generation than its descendant makes the descendant's complete
// version a version mix, so that point cannot be legally recovered.
func TestGenerationRegressionRejected(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "a")},
		[]blk{b("p", "x", 3), b("b", "x", 2), b("b", "y", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{},
		[]int{},
	)
	// b's complete version is generation-regressed relative to p's x, so b is
	// rejected as a version mix.
	if c := findCand(t, mustAnalyze(t, d), "b"); c.Verdict != verifier.Incomplete {
		t.Fatalf("b should be incomplete (generation regression), got %s (%+v)", c.Verdict, c)
	}
	if c := findCand(t, mustAnalyze(t, d), "p"); c.Verdict != verifier.Incomplete {
		t.Fatalf("p: got %s", c.Verdict)
	}
}

// A clean monotone rewrite chain recovers safely.
func TestMonotoneRewriteSafe(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "a")},
		[]blk{b("p", "x", 1), b("b", "x", 2), b("b", "y", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{},
		[]int{},
	)
	if c := findCand(t, mustAnalyze(t, d), "b"); c.Verdict != verifier.Safe {
		t.Fatalf("b should be safe, got %s (%+v)", c.Verdict, c)
	}
}

// A merge checkpoint is a complete version in its own right.
func TestMergeIsComplete(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "p"), vv("m", "a", "b")},
		[]blk{b("a", "x", 1), b("b", "y", 1), b("m", "z", 1)},
		[]grp{group("tx", "x", "y", "z")},
		[]wd{},
		[]int{},
	)
	c := findCand(t, mustAnalyze(t, d), "m")
	if c.Verdict != verifier.Safe {
		t.Fatalf("merge should recover the full group, got %s (%+v)", c.Verdict, c)
	}
}

// ---------------------------------------------------------------------------
// Incremental comparison + observability.
// ---------------------------------------------------------------------------

// TestAddOneBlockIncremental: adding the missing block converts incomplete to
// safe, the incremental result matches the full re-run, and no unrelated
// checkpoint is visited.
func TestAddOneBlockIncremental(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "p")},
		[]blk{b("a", "x", 2), b("b", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{},
		[]int{},
	)
	e, err := verifier.NewEngine(d)
	if err != nil {
		t.Fatal(err)
	}
	base := e.Analyze()
	add := b("a", "y", 2) // completes group tx at a
	ir, err := e.Incremental(base, add)
	if err != nil {
		t.Fatal(err)
	}
	if !ir.Match {
		t.Fatalf("incremental != full re-run: %+v", ir)
	}
	if ir.UnrelatedVisited {
		t.Fatalf("audit visited an unrelated checkpoint: %v", ir.UnrelatedDetail)
	}
	// a must become safe; b stays incomplete (b has only y, and the added
	// block is under a, not an ancestor of b).
	got := map[string]verifier.Verdict{}
	for _, c := range ir.Incremental.Candidates {
		got[c.Point] = c.Verdict
	}
	if got["a"] != verifier.Safe {
		t.Fatalf("a should be safe after completion, got %s", got["a"])
	}
	if got["b"] != verifier.Incomplete {
		t.Fatalf("b should stay incomplete, got %s", got["b"])
	}
	// a was re-audited, b and p reused (the block is not an ancestor of b).
	for _, p := range ir.Reaudited {
		if p != "a" {
			t.Fatalf("unexpectedly re-audited %s", p)
		}
	}
}

// TestIncrementalAddsGenerationRegression: adding a block with a generation
// lower than its descendant creates a mix; the full re-run must agree and the
// affected checkpoint is flagged.
func TestIncrementalAddsGenerationRegression(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{b("a", "x", 5), b("a", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("x", 4)},
		[]int{3},
	)
	e, err := verifier.NewEngine(d)
	if err != nil {
		t.Fatal(err)
	}
	base := e.Analyze()
	ir, err := e.Incremental(base, b("p", "x", 2))
	if err != nil {
		t.Fatal(err)
	}
	if !ir.Match {
		t.Fatalf("incremental/full mismatch: inc=%+v full=%+v", ir.Incremental, ir.Full)
	}
}

// TestUnrelatedNeverVisited sweeps many candidates and asserts the audit only
// ever touches ancestors.
func TestUnrelatedNeverVisited(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "p"), vv("c", "a"), vv("m", "a", "b")},
		[]blk{b("a", "x", 2), b("b", "y", 1), b("c", "y", 2), b("m", "x", 3), b("m", "y", 3)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("y", 1)},
		[]int{1, 2},
	)
	rep := mustAnalyze(t, d)
	for _, c := range rep.Candidates {
		for _, v := range c.Touched {
			if !ancestorOf(d, c.Point, v) {
				t.Fatalf("%s touched unrelated %s", c.Point, v)
			}
		}
	}
}

func ancestorOf(d *verifier.Dataset, point, v string) bool {
	parent := map[string][]string{}
	for _, x := range d.Versions {
		parent[x.ID] = x.Parents
	}
	seen := map[string]bool{}
	var visit func(string)
	visit = func(x string) {
		if seen[x] {
			return
		}
		seen[x] = true
		for _, p := range parent[x] {
			visit(p)
		}
	}
	visit(point)
	return seen[v]
}

// ---------------------------------------------------------------------------
// The headline scenario: a retired member, then an old incremental block
// back-filled so that a newer checkpoint's snapshot re-lists it. The recovery
// point is newer than the retirement, but the materialised block has an old
// generation, so it is a resurrection.
func TestBackfilledOldBlockResurrects(t *testing.T) {
	d := ds(
		// p: y written gen1. a: x revised gen1, y retired at boundary 1.
		// b: a newer checkpoint that rewrites x but not y; someone hands us an
		// old y block (gen 1) written at p. At b the materialised y is p's old
		// block, which the retirement covers.
		[]v{vv("p"), vv("a", "p"), vv("b", "a")},
		[]blk{b("p", "y", 1), b("a", "x", 1), b("a", "y", 1), b("b", "x", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("y", 1)},
		[]int{1},
	)
	c := findCand(t, mustAnalyze(t, d), "b")
	if c.Verdict != verifier.Unsafe {
		t.Fatalf("back-filled old block must be flagged unsafe at b, got %s (%+v)", c.Verdict, c)
	}
	if c.UnsafeWit.Offender.Shard != "y" || c.UnsafeWit.Offender.Gen != 1 {
		t.Fatalf("offender should be the stale y@1, got %+v", c.UnsafeWit.Offender)
	}
}

// The same back-fill, but the member was re-created at a newer generation at
// the new checkpoint: the snapshot is legitimately new, so it is safe.
func TestBackfillWithNewGenerationSafe(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "a")},
		[]blk{b("p", "y", 1), b("a", "x", 1), b("a", "y", 2), b("b", "x", 2)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("y", 1)},
		[]int{1},
	)
	c := findCand(t, mustAnalyze(t, d), "b")
	if c.Verdict != verifier.Safe {
		t.Fatalf("y re-created at gen 2 must be safe at b, got %s (%+v)", c.Verdict, c)
	}
}

// ---------------------------------------------------------------------------
// The fixture itself.
// ---------------------------------------------------------------------------

func TestFixtureBranchCrash(t *testing.T) {
	d := ds(
		[]v{vv("p"), vv("a", "p"), vv("b", "p")},
		[]blk{b("a", "x", 2), b("b", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{retire("m", 3)},
		[]int{1, 2, 3},
	)
	rep := mustAnalyze(t, d)
	if rep.Total != 3 || rep.Incomplete != 3 {
		t.Fatalf("fixture should be 3 incomplete candidates, got %+v", rep)
	}
	// The smallest completion at a is one block.
	for _, c := range rep.Candidates {
		if c.MissingWit == nil || c.MissingWit.Count == 0 {
			t.Fatalf("%s: no completion witness", c.Point)
		}
	}
}

// ---------------------------------------------------------------------------
// Sanity: report counts add up and verdicts are exhaustive.
// ---------------------------------------------------------------------------

func TestReportCounts(t *testing.T) {
	rep := mustAnalyze(t, ds(
		[]v{vv("p"), vv("a", "p")},
		[]blk{b("a", "x", 1), b("a", "y", 1)},
		[]grp{group("tx", "x", "y")},
		[]wd{},
		[]int{},
	))
	if rep.Total != rep.Safe+rep.Unsafe+rep.Incomplete {
		t.Fatalf("counts do not sum: %+v", rep)
	}
	if !reflect.DeepEqual(rep.Candidates[0].Verdict, verifier.Incomplete) {
		t.Fatalf("p should be incomplete, got %s", rep.Candidates[0].Verdict)
	}
}
