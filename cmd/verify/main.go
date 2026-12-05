// Command verify is the offline acceptance verifier.
//
// Usage:
//
//	verify -in task/branch-crash.json [-out report.json] [-add "version,shard,digest,generation"]
//
// It reads a JSON description of a checkpoint store, audits every candidate
// recovery point, and writes a JSON report. With -add it also performs the
// incremental comparison: one block is added, the incremental audit is
// compared with a full re-run, and the report states whether any unrelated
// checkpoint was visited.
//
// The verifier uses only the Go standard library and performs no network or
// database access.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"

	"example.invalid/annot-47758/internal/verifier"
)

func main() {
	var (
		in      = flag.String("in", "", "path to the checkpoint-store JSON (required)")
		out     = flag.String("out", "", "path to write the JSON report (default stdout)")
		addStr  = flag.String("add", "", "optional block to add, as version,shard,digest,generation")
		summary = flag.Bool("summary", true, "print a human-readable summary to stderr")
	)
	flag.Parse()
	if *in == "" {
		fmt.Fprintln(os.Stderr, "verify: -in is required")
		flag.Usage()
		os.Exit(2)
	}

	ds, err := verifier.LoadDataset(*in)
	if err != nil {
		fail(err)
	}
	eng, err := verifier.NewEngine(ds)
	if err != nil {
		fail(err)
	}
	rep := eng.Analyze()

	var result any = rep
	if *addStr != "" {
		blk, err := parseAdd(*addStr)
		if err != nil {
			fail(err)
		}
		ir, err := eng.Incremental(rep, blk)
		if err != nil {
			fail(err)
		}
		// The incremental result carries both reports and the comparison.
		result = ir
		if *summary {
			fmt.Fprintf(os.Stderr, "incremental: match=%v reaudited=%v reused=%v unrelatedVisited=%v\n",
				ir.Match, ir.Reaudited, ir.Reused, ir.UnrelatedVisited)
		}
	}

	data, err := json.MarshalIndent(result, "", "  ")
	if err != nil {
		fail(err)
	}
	data = append(data, '\n')
	if *out != "" {
		if err := os.WriteFile(*out, data, 0o644); err != nil {
			fail(err)
		}
	} else {
		os.Stdout.Write(data)
	}
	if *summary {
		writeSummary(rep)
	}
}

func writeSummary(rep *verifier.Report) {
	fmt.Fprintf(os.Stderr, "audited %d candidate(s): %d safe, %d unsafe, %d incomplete\n",
		rep.Total, rep.Safe, rep.Unsafe, rep.Incomplete)
	for _, c := range rep.Candidates {
		switch c.Verdict {
		case verifier.Safe:
			fmt.Fprintf(os.Stderr, "  %-10s safe        (%d legal plans, cuts %v)\n",
				c.Point, c.Proof.CheckedPlans, c.Proof.CheckedCuts)
		case verifier.Unsafe:
			fmt.Fprintf(os.Stderr, "  %-10s unsafe      first read: %s at gen %d (cut %d)\n",
				c.Point, c.UnsafeWit.Offender.Shard, c.UnsafeWit.Offender.Gen, c.UnsafeWit.Cut)
		case verifier.Incomplete:
			fmt.Fprintf(os.Stderr, "  %-10s incomplete  %s\n", c.Point, c.MissingWit.Argument)
		}
	}
}

func parseAdd(s string) (verifier.Block, error) {
	var b verifier.Block
	parts := splitComma(s)
	if len(parts) != 3 && len(parts) != 4 {
		return b, fmt.Errorf("want version,shard,digest,generation or version,digest,generation; got %q", s)
	}
	b.Version = parts[0]
	b.Shard = parts[1]
	if len(parts) == 4 {
		b.Shard = parts[1]
		b.Digest = parts[2]
		if _, err := fmt.Sscanf(parts[3], "%d", &b.Gen); err != nil {
			return b, fmt.Errorf("generation %q: %w", parts[3], err)
		}
	} else {
		b.Digest = parts[1]
		if _, err := fmt.Sscanf(parts[2], "%d", &b.Gen); err != nil {
			return b, fmt.Errorf("generation %q: %w", parts[2], err)
		}
	}
	b.Member = b.Shard
	return b, nil
}

func splitComma(s string) []string {
	var out []string
	cur := ""
	for _, r := range s {
		if r == ',' {
			out = append(out, cur)
			cur = ""
			continue
		}
		cur += string(r)
	}
	out = append(out, cur)
	return out
}

func fail(err error) {
	fmt.Fprintf(os.Stderr, "verify: %v\n", err)
	os.Exit(1)
}
