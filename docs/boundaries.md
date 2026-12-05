# Proof Boundaries & TCB

Formal tools are only useful when their exact bounds and unverified assumptions are stated plainly. This page lists every property checked in the repository, the exact finite bound or method behind it, and every component inside the Trusted Computing Base (TCB).

## Guarantee and bound summary

| Subsystem | Property checked | Proof or test method | Exact bound / assumption |
| --- | --- | --- | --- |
| `K-IR` (`core.rkt`) | Signed 64-bit arithmetic, array bounds, non-negativity, conservation | Rosette + Z3 SMT (`fresh-vc`) | `1 <= accounts <= 64`, 64-bit signed ints `[-2^63, 2^63 - 1]`, Z3 timeout `10,000 ms` |
| `K-IR` policies (`sequent.rkt`) | Custom transition rules (`ledger-policy.rkt`, `ledger-rules.rkt`) | Bounded sequent derivation + Z3 | Derivation depth fuel `128`; concrete ASTs only |
| `K-IR` durability trace (`protocol-rules.rkt`) | Linear `begin → append → sync → commit` order | Linear type/state checker | Verifies declared trace per transition; host runtime implements actual I/O |
| `Q-IR` equivalence (`q-core.rkt`) | Bag equivalence `eval(spec) == eval(opt)` | Rosette + Z3 K-relation proof | Bounded base tables `M = 3` (non-recursive), `M = 2` (fixpoint), `NOT NULL` only, Z3 timeout `15,000 ms` |
| `Q-IR` tenant isolation (`q-rules.rkt`) | Semantic non-interference across `DB_1` and `DB_2` | Rosette + Z3 K-relation proof | Same `M = 3` / `M = 2` table bounds; `text` columns modeled as interned integer IDs |
| `Q-IR` PII taint (`q-rules.rkt`) | No `pii`-tagged column in `public` or `analytics` output | Static column provenance check | Covers output columns and aliases; does not model side channels (e.g. timing or row-count inference) |
| `Q-IR` Datalog (`q-datalog.rkt`) | Stratified negation + bounded fixpoint | Bellman-Ford cycle check + `q-core` | Symbolic proofs unroll fixpoint to depth `D = 3`; SQL `WITH RECURSIVE` runs to full fixpoint at runtime |
| `Q-IR` SQL engines (`check-postgres.sh`) | Bag equality across PostgreSQL, SQLite, and `q-core` | Offline differential testing | Finite randomized datasets over ephemeral Unix-socket Postgres + SQLite |
| `T-IR` rollout (`rollout.maude`) | 6 promotion, abort, crash, and migration invariants | Maude exhaustive `search` | Exhaustive for thresholds `K = 1, 2, 5`; not an unbounded induction proof over all `K` |
| Tier 1.5 rollout (`lynx/`) | Totality, no early promotion, exact evidence, monotonic `v2`, abort safety on `ledger_rollout.beam` | Lean 4 kernel (`josevalim/lynx`, `LYNX_EXPORT=1`) | Unbounded `K > 0`, zero `sorry`/`native_decide`; requires Lean `>= 4.36.0` (`checks/check-lynx.sh`) |
| Tier 1.5 ref validation (`lynx/`) | Totality, invariants, transfer conservation, deltas, `v2` cap on `ledger_ref`/`v2` + pure `ledger_wire` | Lean 4 kernel (`josevalim/lynx`) | Compiled 4-account BEAM bytecode; excludes `binary_to_integer` / `io_lib:format` wire codecs |
| Tier 1.5 OTP concurrency (`lynx/`) | Split-brain epoch fencing, idempotency, shadow crash/mismatch isolation, promotion reachability | Lean 4 deep OTP interleaving (`expects:` / `reaches:`) | Pure BEAM processes (`ledger_ctl` + `ledger_store_sim` + `ledger_transport_proc`); excludes OS ports/disk/Postgres |
| Worker + rollout DST (`platform_dst.c`) | Recovery, idempotency, torn-tail refusal, rollout safety | Seeded deterministic simulation | `2,000` schedules × `64` steps (`128,000` ops) + `--selftest-fault` mutation check |
| Oracle & mutations (`check-ledger.sh`) | C99 worker matches Erlang ref; bugs fail checks | Differential testing + mutation testing | `10,000` transitions (`random-seed 42`) + 4 injected bugs (overflow, frozen, conservation, shadow fault) |
| Responsive layout (`layout.rkt`) | Non-overlapping buttons, min height `44px`, max gap | Z3 optimization + exhaustive sweep | Integer viewports `320px..2560px`; single-row button geometry only |

## Important semantic caveats

1. **Bounded small-scope verification for `Q-IR`:** Cosette-style K-relation proofs are exhaustive for all databases up to `M = 3` rows per table (`M = 2` for fixpoint) and recursion depth `D = 3`, not unbounded relational equivalence over arbitrary cardinalities or cyclic graphs deeper than `D = 3`.
2. **`NOT NULL` 2-valued SQL:** `q-core.rkt` models 2-valued logic and enforces `NOT NULL` on every generated DDL column. Hand-edited tables containing `NULL` values fall outside the model.
3. **String semantics in `Q-IR`:** `text` columns are modeled symbolically as opaque interned integer IDs supporting equality (`=` / `!=`). Collation, `LIKE`, substring ops, and locale-dependent ordering are intentionally excluded from `Q-IR`.
4. **Solo5 block durability:** Solo5 has no hardware flush hypercall. `worker/platform_solo5.c` refuses to acknowledge `plat_wal_sync` (always returns `-1`) so the host control plane remains the sole durability authority.
5. **Offline vs. production PostgreSQL:** `checks/check-postgres.sh` proves single-node ephemeral PostgreSQL behavior (including `FOR UPDATE` epoch fencing via `pg_port.c`), not multi-region replication, disk controller firmware bugs, or network TLS configuration.
6. **Lynx BEAM scope (`lynx/`):** Lean 4 proofs via `josevalim/lynx` cover pure compiled Erlang modules (`ledger_rollout`, `ledger_ref`, `ledger_ref_v2`, `ledger_wire:migrate_v1_to_v2/2`, `ledger_wire:valid_event/2`) and OTP message passing (`ledger_ctl` + `ledger_store_sim` + `ledger_transport_proc`). External OS I/O (`ledger_transport_port`, C99 workers, `disk_log`, `libpq`/PostgreSQL, Solo5) and string/binary codec BIFs (`binary_to_integer`, `io_lib:format`) stay outside Lynx and are qualified by the offline checks.

## Trusted Computing Base (TCB)

To trust the compiled artifacts, you must trust the following components:

* **Small verification kernels & emitters:** `compiler/core.rkt`, `compiler/q-core.rkt`, `compiler/q-schema.rkt`, `compiler/q-datalog.rkt`, `compiler/vc-scope.rkt`, `compiler/rollout-compiler.rkt`, and `compiler/layout.rkt`.
* **External formal & execution toolchains:** Racket, Rosette, Z3, Maude, Lean 4 + `josevalim/lynx` (for Tier 1.5 proofs), the C99 compiler (`cc` / Solo5 toolchain), Erlang/OTP (`erlc`, `beam`, `disk_log`), SQLite (`libsqlite3`), and PostgreSQL (`postgres`, `libpq`).
* **Thin runtime glue:** `worker/worker_app.c`, `worker/platform_*.c`, `runtime/ledger_ctl.erl`, `runtime/ledger_transport_port.erl`, `runtime/ledger_wire.erl`, `runtime/ledger_store*.erl`, and `runtime/pg_port.c`.

## Explicitly outside the TCB

* **User policy modules** (`specs/ledger-policy.rkt`, `compiler/ledger-rules.rkt`, `compiler/q-rules.rkt`) — cannot bypass `core.rkt` or `q-core.rkt` or fabricate unchecked code.
* **CEGIS proposers** (`compiler/cegis.rkt` `--proposer mock` or any external `--proposer-cmd` / LLM agent) — every candidate spec is verified from scratch by the trusted compiler before acceptance.
* **Documentation generator** (`docs/build.rkt`) — pure static Markdown-to-HTML builder verified offline by `checks/check-docs.sh`.
