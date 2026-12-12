# Supercompilation qualification

Baseline 436f744. The previous Darwin run failed query, PostgreSQL and compiler checks.
Plan: restore Q-IR, implement typed driving with independent validation, exercise recursive fusion and interpreter specialization, integrate runtime and benchmark both paths. Keep empirical measurements separate from proofs.

## Q-IR baseline repair
Normalized pairs now pass the same name/type checks on reentry. Column lookup returns its two values outside the single-value search. Local q-core and q-compiler tests passed (23).

## Recursive driving

Run from the repository root with Racket, Rosette, Z3, Erlang and a C99 compiler.

```sh
racket compiler/process-emit.rkt specs/discount.rktd /tmp/discount
cat /tmp/discount/{graph,residual,proof}.rktd
sh checks/check-process.sh
```

The source is a data-only Racket datum (configuration vector represented as a list, immutable procedure dictionary, producer list, fold). Input data is Nil or Cons of a nonnegative signed 64-bit value and another list. Named scalar procedures accept x and can see the accumulator s. Producers run with s=0. A static (field i) reads a checked configuration slot. Scalars support +, -, =, <, <=, if and call. A fold tests its Boolean guard before changing state. Failure returns the old state and accepted effect prefix. Success appends the ordered scalar effects evaluated in the previous state. No effect is executed during speculation.

The executable interpreter materializes each producer. Specialization drives that interpreter's fixed traversal scheme against static program syntax and deployment fields, leaving the input list and initial accumulator dynamic. The discount example reads field zero, filters, calls a named function, filters again and folds. Under the first predicate the second predicate is provably true. The initially redundant overflow test becomes necessary again when the accumulator grows. Homeomorphic embedding detects growth from 0 to (+ 0 ...). Anti-unification abstracts the differing slot and the driver revisits the body with arbitrary s. Exact configurations fold by memo lookup, instances of the generalized root by passing their new accumulator. Residual recur always consumes one cell. Fuel and syntax limits return an interpreter artifact. Invalid programs and failed proof obligations raise errors.

This is a first projection for a restricted list language. Recursion is structural in the producers and fold. Scalar procedures form a DAG. The compiler does not accept arbitrary recursive Racket functions or self-apply. The graph is a trace of unfold, split, generalize and back edges. The proof file summarizes checked obligations, not an independently checkable solver certificate.

## What the checker establishes

For each input cell x and accumulator s in [0, INT64_MAX], the source and residual step have identical continuation/rejection, state and ordered trace. Checked arithmetic uses unbounded Rosette integers with signed range obligations. The next state satisfies the same domain. Nil returns the incoming state and empty trace in both semantics. Cons either terminates with identical observations or appends identical prefixes and recurs on the same shorter tail with equal state. Thus induction applies to every finite list under the model. This relies on pure, total producers, the fixed recursion scheme and the source one-cell semantics. The interpreter, compiler backend, foreign ABI, solver and implementation of the induction scheme are not themselves proved correct.

The dispatch function compares the entire program including configuration and falls back to interpretation on change. Generated C and Erlang have configuration checks for their particular compiled program. Bind the artifact to the correct code version at deployment. Erlang returns fallback on mismatch. C returns status -2 for an invalid domain or stale configuration and -1 for insufficient trace buffer. Pass separate arrays of the declared lengths, with enough trace space for all emitted effects. Discard partial results on negative status. No change to journal ownership or controller routing is required. These functions are pure helpers, not an automatically deployed OTP release.

## Measurements

Apple Silicon macOS, loaded host, one paired run. Same cc -O2 C99 harness, 2,000 batches of 4,096 items, varying the first input, discount 5. Baseline is a hand-written materializing C implementation of the sample, not the Racket interpreter. Both checksums were 389570842.

| Metric | Materializing | Fused |
|---|---:|---:|
| C source bytes | 904 | 660 |
| Executable bytes including harness | 50424 | 50424 |
| Intermediate arrays in source | 3 | 0 |
| Heap allocations in either implementation | 0 | 0 |
| Retired instructions per batch | 117567 | 75349 |
| Mean microseconds per batch | 4.439 | 4.100 |
| Items per second | 922626437 | 999024385 |

The instruction difference survives optimization on this workload. Binary sizes are equal. Timing is sensitive to contention. The harness reads process counters on Darwin and reports zero if unavailable. Source array counts do not measure optimized stack size. The CLI reported 17 ms CPU / 404 ms elapsed for driving plus validation and 3 ms CPU / 29 ms elapsed for proof replay, excluding module startup. No general speedup is inferred.

## SQL

The SQL compiler fuses adjacent selections under projection without crossing joins or aggregates. Per row, applying two filters multiplies its multiplicity by both truth indicators, equivalent to conjunction on these non-null predicates. Recheck scope and bag equality against the original specification. Rosette query checks use the existing bounded database and recursion models. Real database differential tests are empirical.

## Qualification ledger — 2026-12-11, starting at 436f744

- dbd9fae repaired normalization and column resolution. An intermediate run passed SQL comparison but returned failed on the first PostgreSQL controller deposit. It was superseded by the full run below. Root cause of that transient failure is unknown. No timeout or assertion was relaxed.
- e7acb27 added recursive specialization and independent model checks. 4bca816 added selection fusion. The focused query compiler, Datalog and rule suites passed 34 tests in normal per-module processes. A separate exploratory raco test --direct invocation shared Rosette state across modules and failed. Use the isolated test runner as in check.sh.
- Final offline Nix check on aarch64-darwin passed all nine checks. Compiler (94 plus 19 process tests), query (55 tests and SQLite differential), and real PostgreSQL ran fresh. PostgreSQL passed constraints, exact three-way bag differential, durable migration, SIGKILL recovery and epoch fencing. Layout, rollout with mutations, docs, ledger, DST and Solo5 ABI were unchanged cache hits. The ledger suite includes 10,000 events per version and mutation counterexamples. The default worker, checkout, queries and docs packages built offline. Pinned Rosette bytecode is a shared Nix build dependency for the changed checks and packages.
- Native Linux checks used Racket-generated sources and oracle frames from Darwin with Ubuntu GCC 13.3 in x86_64 and aarch64 guests. Each passed 10,000 v1 and 10,000 v2 sanitizer differential frames, the freestanding mock Solo5 guest, the reproducible seed-19 disabled-sync mutation and 2,000 DST schedules. ASan and UBSan enabled, leak detection disabled. Neither guest provided Nix or Racket. The isolated offline linux/amd64 Nix image lacked the locked nixpkgs source. Full Linux Nix, BEAM and SQL qualification remain unverified. Hardware Solo5 was not exercised.

Additional one-run paired measurements. Generic then fused. All checksums matched 389570842. Linux hosts were virtualized and instruction counters unavailable. These are workload observations, not deployment budgets.

| Environment | Bytes including harness | Mean us/batch | Items/s | Instructions/batch |
|---|---|---|---|---|
| Darwin Nix | 33880 / 33880 | 13.000 / 6.154 | 315076922 / 665637436 | 118999 / 75399 |
| Linux x86_64 | 16320 / 16360 | 10.578 / 6.802 | 387204517 / 602219302 | unavailable |
| Linux aarch64 | 70824 / 70864 | 8.540 / 3.395 | 479628157 / 1206330348 | unavailable |

The Linux binaries grew by 40 bytes each. Nix and local Darwin timing differ substantially. No statistically stable latency or cross-host ranking is claimed.
