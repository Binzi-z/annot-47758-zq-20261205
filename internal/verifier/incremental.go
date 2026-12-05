package verifier

import (
	"encoding/json"
	"fmt"
	"sort"
)

// IncrementalResult is the outcome of "add one block, then compare the
// incremental audit with a full re-run".
type IncrementalResult struct {
	Incremental *Report `json:"incremental"`
	Full        *Report `json:"fullRerun"`
	// Match is true when every candidate's verdict, proof and witnesses are
	// identical between the incremental audit and the full re-run.
	Match bool `json:"match"`
	// Reaudited lists the candidates whose ancestor closure reaches the added
	// block (or whose verdict had to be recomputed because the global ledger
	// cut changed).
	Reaudited []string `json:"reaudited"`
	// Reused lists the candidates whose result was carried over.
	Reused []string `json:"reused"`
	// Changed lists candidates whose verdict differs from the previous report.
	Changed []string `json:"changed"`
	// UnrelatedVisited is true when any audit consulted a checkpoint that is
	// not an ancestor-or-self of the candidate it was auditing. It should
	// always be false; a true value is a bug in the audit's reach.
	UnrelatedVisited bool `json:"unrelatedVisited"`
	// UnrelatedDetail names each offending (candidate, checkpoint) pair.
	UnrelatedDetail []string `json:"unrelatedDetail,omitempty"`
	Added           Block    `json:"added"`
}

// Incremental compares a full re-run after adding block add against an
// incremental audit that reuses baseReport for candidates the block cannot
// affect.
func (e *Engine) Incremental(baseReport *Report, add Block) (*IncrementalResult, error) {
	// The new dataset: same input plus one block.
	nd := *e.d
	nd.Blocks = append(append([]Block(nil), e.d.Blocks...), add)
	ne, err := NewEngine(&nd)
	if err != nil {
		return nil, err
	}
	full := ne.Analyze()

	// If the implicit ledger cut is derived from the data, a new block with a
	// larger generation changes the global cut and nothing can be reused.
	cutsChanged := !sameInts(e.cuts(), ne.cuts())

	// The block can only change a candidate whose ancestor closure contains
	// the checkpoint the block was written at.
	affected := func(point string) bool {
		if cutsChanged {
			return true
		}
		return ne.g.Ancestors[point][add.Version]
	}

	// Index prior results.
	prior := make(map[string]CandidateReport, len(baseReport.Candidates))
	for _, c := range baseReport.Candidates {
		prior[c.Point] = c
	}

	res := &IncrementalResult{Full: full, Added: add, Match: true}
	inc := &Report{}

	for _, fc := range full.Candidates {
		var cr CandidateReport
		if affected(fc.Point) {
			ne.touched = make(map[string]bool)
			cr = ne.analyzePoint(fc.Point)
			cr.Notes = append(cr.Notes, ne.notes...)
			for v := range ne.touched {
				cr.Touched = append(cr.Touched, v)
			}
			sort.Strings(cr.Touched)
			res.Reaudited = append(res.Reaudited, fc.Point)
		} else if p, ok := prior[fc.Point]; ok {
			cr = p
			res.Reused = append(res.Reused, fc.Point)
		} else {
			cr = fc
			res.Reaudited = append(res.Reaudited, fc.Point)
		}
		inc.Candidates = append(inc.Candidates, cr)
		switch cr.Verdict {
		case Safe:
			inc.Safe++
		case Unsafe:
			inc.Unsafe++
		case Incomplete:
			inc.Incomplete++
		}
		if p, ok := prior[fc.Point]; ok && p.Verdict != cr.Verdict {
			res.Changed = append(res.Changed, fc.Point)
		}
		// Compare the result payload, ignoring the observability annotations.
		if !samePayload(cr, fc) {
			res.Match = false
		}
	}
	inc.Total = len(inc.Candidates)
	res.Incremental = inc

	// Observability: no audit may look at a checkpoint outside the candidate's
	// ancestor closure.
	for _, cr := range append(append([]CandidateReport(nil), full.Candidates...), inc.Candidates...) {
		for _, v := range cr.Touched {
			if !ne.g.Ancestors[cr.Point][v] {
				res.UnrelatedVisited = true
				res.UnrelatedDetail = append(res.UnrelatedDetail,
					fmt.Sprintf("%s audited %s, which is not an ancestor", cr.Point, v))
			}
		}
	}
	res.UnrelatedDetail = dedupe(res.UnrelatedDetail)
	sort.Strings(res.UnrelatedDetail)
	sort.Strings(res.Reaudited)
	sort.Strings(res.Reused)
	sort.Strings(res.Changed)
	return res, nil
}

// samePayload compares a candidate report without its Touched/Notes fields.
func samePayload(a, b CandidateReport) bool {
	a.Touched, b.Touched = nil, nil
	a.Notes, b.Notes = nil, nil
	return canonical(a) == canonical(b)
}

func canonical(v any) string {
	data, err := json.Marshal(v)
	if err != nil {
		return fmt.Sprintf("%#v", v)
	}
	return string(data)
}

func sameInts(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}
