# Offline checkpoint-recovery acceptance verifier

A Go (standard library only) offline verifier for a content-addressed,
generational checkpoint store. It reads a JSON description of the store and,
for every candidate recovery point, classifies the point as:

- **safe** — every structurally legal recovery is free of resurrection,
  accompanied by a proof;
- **unsafe** — some legal recovery resurrects a retired member, accompanied by
  a shortest unsafe recovery sequence; or
- **incomplete** — no structurally legal recovery exists, accompanied by a
  minimal missing-block witness.

It also performs an incremental comparison: add one block, audit incrementally,
re-run in full, compare the two, and report whether any checkpoint unrelated to
the audited point was visited.

No network, database, or third-party dependency is used. Only the Go standard
library.

## Build and run

```sh
go build ./...
go test ./...

# Audit the bundled fixture (compact tuple dialect):
go run ./cmd/verify -in task/branch-crash.json

# Audit and then add one block, comparing incremental vs full re-run:
go run ./cmd/verify -in task/branch-crash.json -add 'a,y,a+y,2'

# Write the report to a file, suppress the human summary on stderr:
go run ./cmd/verify -in task/branch-crash.json -out report.json -summary=false
```

`-add` accepts `version,shard,digest,generation` or `version,digest,generation`.

## Input format

Two dialects are accepted. The compact tuple dialect (used by
`task/branch-crash.json`) is:

```json
{
  "versions":    [["p", 0], ["a", "p"], ["b", "p"]],
  "blocks":      [["a", "x", 2], ["b", "y", 1]],
  "groups":      [["tx", ["x", "y"]]],
  "withdrawals": [["m", 3]],
  "crashCuts":   [1, 2, 3]
}
```

- `versions`: `[id, parent]`. A `0`, `""`, or `null` parent (or a missing
  second element) means "root". A parent array `["a","b"]` is a merge.
- `blocks`: `[checkpoint, shard, generation]`, or
  `[checkpoint, shard, digest, generation]`, or an object
  `{"version","shard","digest","generation","member"?}`.
- `groups`: `[id, [shards...]]`, optional third element `[commitMarks...]`.
- `withdrawals`: `[member, boundary]`, optional third element a `scope`
  (`"subtree"`, `"member"`, `"global"`; default `subtree`), optional fourth
  element `[targets...]`.
- `crashCuts`: the retirement-ledger persistence points. If omitted, the ledger
  is assumed fully persisted up to the largest generation observed.
- `candidates` (optional): restrict the audited recovery points; default is
  every checkpoint.

An object dialect with named fields is also accepted, including a top-level
`commitMarks` map of group id to version list. See `ParseDataset`.

## Semantics

**Materialisation.** The materialised state of shard `s` at checkpoint `v` is
the block for `s` written at the newest ancestor-or-self of `v` (largest
topological rank; ties at merges are broken by a deterministic Kahn order).
Checkpoint `v` is *complete* for a group when every group shard is
materialised at `v`.

**One version per group.** A transaction group is recovered only from a single
complete checkpoint: all of its shards come from that one snapshot. Reading
`x` from one checkpoint and `y` from another is version mixing and is never
legal.

**Common ancestor across groups.** Different groups may be drawn from
different branches, but their selected checkpoints must share a common
ancestor (a single connected history). This forbids stitching disconnected
histories together and is the "one complete version with a common ancestor"
rule.

**Generations.** A block's generation must be monotone along the ancestor
chain. A back-filled block with a generation below a descendant is a version
mix; the checkpoint it makes "complete" is not selectable.

**Retirement records.** A retirement `(member, boundary, scope)` is a
tombstone. After it takes effect, no object of that member may be read at a
generation `<= boundary`. An object re-created at a generation `> boundary` is
a new generation and is legal. `subtree` scope covers the member and every
nested sub-path (the deletion lower bound on subdirectories); `member` covers
only the exact path; `global` covers everything.

**Independent ledger persistence.** The retirement ledger has its own crash
boundary. A ledger snapshot recoverable at crash cut `c` knows exactly the
retirements with `boundary <= c`. A recovery is *safe* only if it is
compatible with every recoverable snapshot. It is *unsafe* when some
recoverable snapshot knows a retirement that the recovery violates — i.e. the
recovery resurrects a member that the ledger already recorded as retired.
This is why a half-written retirement ledger does not silently turn a
resurrection into a safe recovery: an older snapshot that did persist the
record still makes the recovery unsafe.

## Report

For each candidate the JSON report carries a `verdict` plus:

- `proof` (safe): the number of legal plans enumerated, the crash cuts
  checked, the shared ancestor points, and one evidence row per materialised
  read showing why it escapes every retirement in force at every cut.
- `unsafeWitness`: a shortest unsafe recovery sequence (the offending group
  read first, `prefixLen: 1`), the full plan it belongs to, the winning crash
  cut, the offending read, the retirement it violates, and the argument.
- `missingWitness` (incomplete): the minimal set of `(checkpoint, shard)`
  blocks whose addition makes some legal recovery exist, with the plan they
  complete. When the impossibility is structural (no shared ancestor, or a
  fixed commit mark that cannot be satisfied), it says so and explains why
  adding data cannot help.
- `touched`: every checkpoint whose block table was consulted while auditing
  this point. By construction these are ancestors of the point; the
  incremental comparison uses this to prove unrelated checkpoints are never
  visited.

With `-add`, the output also contains `incremental` (the reused/re-audited
report), `fullRerun` (a fresh full audit), `match` (whether the two agree),
`reaudited`, `reused`, `changed`, and `unrelatedVisited` (always false; true
would indicate a bug in the audit's reach).

## Tests

`go test ./internal/verifier` runs, among others:

- **Differential fuzz** over thousands of generated small branch ledgers
  (fork/merge DAGs, blocks, groups, commit marks, retirements, crash cuts).
  An independent brute-force oracle re-derives each verdict, plan count, safe
  proof row, unsafe witness, and incomplete completion, and the two must
  agree.
- **Differential incremental**: add one block, compare the incremental API
  against a full re-run and against the oracle; assert no unrelated checkpoint
  is visited.
- **Focused regressions** for the headline scenarios: a retired member
  re-listed by back-filled old blocks (unsafe), re-creation at a newer
  generation (safe), re-creation at the boundary generation (unsafe), subtree
  vs exact-member deletion scope, version mixing within a group (incomplete),
  different branches sharing a common ancestor, disconnected histories,
  generation regression, merges, and half-written retirement ledgers.
