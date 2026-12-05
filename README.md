# Ledger projection

The compiler elaborates a guarded N-account ledger specification (`K-IR`) to checked core expression trees and a verified relational/Datalog query layer (`Q-IR`). Rosette checks each expression tree and query independently of user-extensible sequent rules, and deterministic emitters generate C99, Erlang, PostgreSQL SQL, and SQLite SQL. OTP owns worker processes, receipts, and durable commits. The native worker has no mutable application state or journal authority of its own.

## Repository layout

- `specs/` — Declarative inputs: ledger transition specs (`ledger.json`, `ledger-v2.json`), custom sequent policies (`ledger-policy.rkt`), rollout state machine (`rollout-spec.rkt`), relational schema and queries (`q-schema.json`, `queries.json`), and viewport layout (`checkout.json`).
- `compiler/` — Trusted Rosette kernels (`core.rkt`, `q-core.rkt`), sequent rule engine and diagnostics (`sequent.rkt`, `vc-scope.rkt`, `diagnostics.rkt`, `protocol-rules.rkt`, `ledger-rules.rkt`, `q-rules.rkt`), Datalog elaborator (`q-datalog.rkt`), compilers (`compiler.rkt`, `q-compiler.rkt`, `rollout-compiler.rkt`, `layout.rkt`, `store-schema.rkt`), and offline CEGIS harness (`cegis.rkt`).
- `runtime/` — OTP supervision and control plane (`ledger_sup.erl`, `ledger_ctl.erl`, `ledger_wire.erl`) plus pluggable durable storage (`ledger_journal.erl`, `ledger_store.erl`, `ledger_store_journal.erl`, `ledger_store_sim.erl`, `ledger_store_pg.erl`, `ledger_pg_port.erl`, `pg_port.c`).
- `worker/` — Replaceable native compute plane (`platform.h`, `worker_app.c`) with POSIX (`platform_posix.c`), deterministic simulation (`platform_dst.c`), and Solo5 (`platform_solo5.c`, `solo5_abi.h`, `solo5-manifest.json`, `solo5-run.sh`, `vendor/solo5/solo5.h`) backends.
- `generated/` — Checked-in reference snapshots verified for drift (`rollout.maude`, `ledger_rollout.erl`, `schema.sql`).
- `checks/` — Offline qualification runners, differential oracles, and fault fixtures (`check-*.sh`, `oracle.rkt`, `q-oracle.rkt`, `check-mutations.rkt`, `check-layout.rkt`, `shadow-fault.c`, `solo5-mock.c`, `q_sqlite_runner.c`, `q_pg_runner.c`, `ledger_*_check.erl`).

## Build and qualify

With the locked Nix inputs and build dependencies available locally:

```sh
nix flake check --offline
nix build --offline
nix build --offline .#checkout
nix build --offline .#queries
```

The default package builds the verified four-account worker. The `checkout` package emits verified CSS, and the `queries` package emits `schema_pg.sql`, `queries_pg.sql`, `schema_sqlite.sql`, and `queries_sqlite.sql`. Eight independently cached Nix checks cover the compiler, rollout model, deterministic simulation, ledger/OTP, CSS layout, Solo5 ABI, `Q-IR` + SQLite differential verification (`checks.query`), and ephemeral real PostgreSQL qualification (`checks.postgres`). With Racket, Rosette, Z3, Maude, Erlang, PostgreSQL, SQLite, and a C99 compiler on `PATH`, run `./check.sh` (or `sh checks/check-query.sh` and `sh checks/check-postgres.sh` individually). Darwin 27 uses UBSan because the pinned ASan runtime hangs during initialization; Linux uses ASan and UBSan.

## Account semantics and proof boundary

`specs/ledger.json` declares an N-account capacity (`1 <= accounts <= 64`; a single-account ledger is simply `{"accounts": 1, ...}`) and transition rows containing an event name, guard, successor balance array, successor frozen array, conservation contract, and effect sequence. Row indexes identify events and accepted outputs: deposit (0), withdraw (1), transfer (2), freeze (3). Rejection preserves state and returns tag `-1`. Balances are signed 64-bit nonnegative integers, flags are `0` or `1`, and account indices are zero-based. The native worker accepts rows of whitespace-separated integers in the order `balances[0..N-1]`, `frozen[0..N-1]`, `event`, `from`, `to`, `amount`, and replies with `balances[0..N-1]`, `frozen[0..N-1]`, `tag`.

The trusted kernel (`compiler/core.rkt` + `compiler/compiler.rkt`) verifies array indexes and values, every arithmetic node under its path condition, successor ranges, and the exact mathematical conservation or credit/debit delta. From an initial zero state, inductive total supply stays within `INT64_MAX`. The local arithmetic proof domain also admits independently valid account balances whose mathematical total exceeds `INT64_MAX`, requiring explicit destination overflow safety even for transfers without enlarging the reachable supply invariant. Both transfer mutations (`checks/check-mutations.rkt`) are rejected with concrete counterexamples. Rule names identify failed custom obligations, and the compiler verifies concrete tree shape and fresh verification conditions independently of the elaborating rule.

A named transaction progresses through `begin`, `journal-append`, `journal-sync`, and `commit`, or aborts from a live state. Tokens must be consumed. This proves the declared sequence, while OTP tests exercise actual durable event ordering. The exact C and Erlang emissions are tested against the concrete interpreter (`checks/oracle.rkt`) over 10,000 inputs. The compiler, emitted code, native compiler, OTP, and operating system define the execution boundary; no end-to-end machine-code proof is claimed.

## Verified relational & stratified Datalog layer (`Q-IR`)

`specs/q-schema.json` and `compiler/q-schema.rkt` define the multi-tenant ledger and RBAC catalog (`accounts`, `transfers`, `org_edges`, `org_members`, `org_accounts`) with mandatory `NOT NULL` columns, `K-IR`-derived `CHECK` constraints (`balance >= 0`, `0 <= frozen <= 1`, `amount > 0`), safe SQL identifier validation, and column security tags (`tenant-key`, `pii`).

`compiler/q-core.rkt` is the small trusted relational kernel (mirroring `compiler/core.rkt`). All ASTs must be `concrete?`, all SMT proofs execute under `fresh-vc`, and only `q-core.rkt` renders SQL. Generated SQL emits only verified catalog identifiers, validated static integer/boolean literals, and strict positional bind parameters (`$1, $2, ...` for PostgreSQL; `?1, ?2, ...` for SQLite) — runtime values are never interpolated, preventing SQL injection by construction.

- **Cosette-style K-relation bag equivalence (`verify-q-equiv`):** Evaluates `spec` and optional optimized rewrite `opt` over bounded symbolic K-relations (`(krow tuple mult)` with `mult >= 0`) satisfying table `CHECK` constraints, verifying exact output bag equality across all tuples and bind parameters. On counterexample (`sat?`), only concrete rows with `mult > 0` are extracted into a structured `stage: "query-equiv"` JSON diagnostic.
- **Semantic tenant non-interference (`Rule:Tenant-Isolation`):** Wired into `compiler/sequent.rkt` (`compiler/q-rules.rkt`), constructs two symbolic databases `DB_1` and `DB_2` agreeing identically on all rows where `row.tenant_id = ctx.tenant_id` while allowing cross-tenant rows (`row.tenant_id != ctx.tenant_id`) to vary arbitrarily in values and multiplicities, and verifies exact bag equality `eval-krel(Q, DB_1) == eval-krel(Q, DB_2)`. Missing tenant filters, cross-tenant join leaks, `OR` bypasses, and leaky aggregates fail compilation with concrete leaking cross-tenant rows (`stage: "query-sequent"`, `rule: "tenant-isolation"`).
- **PII column tainting (`Rule:No-PII-Leak`):** Statically rejects projecting any `pii`-tagged column (including through aliases or unions) in `public` or `analytics` scopes (`stage: "query-sequent"`, `rule: "no-pii-leak"`).
- **Stratified Datalog RBAC (`compiler/q-datalog.rkt`):** Checks range-restriction safety and Bellman-Ford stratification (statically rejecting cyclic negation) before elaborating Horn-clause rules (e.g., `reachable-org` and `can-view-account`) down to `q-core.rkt` `fixpoint` + `join` + `distinct`. Elaborated Datalog queries pass the exact same `Rule:Tenant-Isolation` and schema checks and compile to standard `WITH RECURSIVE ... UNION ...` CTEs in both PostgreSQL and SQLite.

### Exact `Q-IR` proof bounds

The Rosette symbolic proofs are **bounded model checks**, not unbounded first-order theorem proofs:

1. **Bounded K-relation table size `M`:** Symbolic tables have `M = 3` symbolic rows (each with symbolic multiplicity `mult >= 0`) for non-recursive queries, and `M = 2` rows for recursive (`fixpoint`) queries. For `Rule:Tenant-Isolation`, rows are partitioned into shared in-tenant rows (`M - 1`) and independent cross-tenant rows (`1` per database) per table.
2. **Bounded symbolic recursion depth `D`:** `fixpoint` unrolls up to symbolic depth `D = 3` during Rosette verification, while compiling to unbounded set-fixpoint `WITH RECURSIVE ... UNION` in PostgreSQL and SQLite (and unbounded exact least-fixpoint iteration in `eval-q-concrete`).
3. **`NOT NULL` 2-valued logic assumption:** All schema columns are enforced `NOT NULL` in generated DDL and `compiler/q-schema.rkt`, so `compiler/q-core.rkt` models exact 2-valued SQL logic (3-valued `NULL` semantics and nullable `OUTER JOIN`s are outside the trusted kernel).
4. **String modeling:** `text` columns are modeled as symbolic interned integer IDs in Rosette (exact for `=`/`!=`, projection, grouping, and distinct; string collation, `LIKE`, and regex predicates are out of scope).
5. **Differential qualification:** `checks/check-query.sh` and `checks/check-postgres.sh` execute the exact emitted `schema_sqlite.sql`, `queries_sqlite.sql`, `schema_pg.sql`, and `queries_pg.sql` against real SQLite (`sqlite3_prepare_v2`/`sqlite3_bind_*`) and real ephemeral PostgreSQL (`PQexecParams` over a short Unix domain socket, zero TCP) on a shared multi-tenant + cyclic/diamond org-hierarchy dataset, asserting 100% exact bag equality against `q-core.rkt`'s `eval-q-concrete` and asserting `CHECK`/`NOT NULL` rejection directly inside both engines.

## Rollout, migration and recovery

`specs/rollout-spec.rkt` declares simultaneous state updates, guarded signals, and commands. `compiler/rollout-compiler.rkt` emits the Maude model, pure `ledger_rollout.erl`, and C rollout header (`generated/rollout.maude` and `generated/ledger_rollout.erl` are checked for drift). The finite Maude model checks no early promotion, successful `equiv` and `migrate` promotion, no downgrade after migration, and recovery after abort at thresholds `1`, `2`, and `5`.

Start a four-account journal-backed ledger with `ledger_sup:start_link(WorkerPath, JournalPath, 4)`. Identified commands use `{event, BinaryCommandId, Event, From, To, Amount}`. Identical retries return their original receipt; payload changes return `command_id_conflict`. Omit the ID for non-idempotent commands.

`{upgrade, Path, K}` shadows an equivalent worker against the current reference. `{upgrade_migrate, Path, K}` shadows v2 against its own reference on migrated state. The example v2 (`specs/ledger-v2.json`) caps transfers at `100` and preserves the array schema. During shadowing, v1 continues serving and committing its own results. Promotion persists the triggering v1 receipt, post-event state, v2 path, version, and match evidence in one synced journal record. The next request uses v2. Recovery restores the selected worker and reference version. Keep immutable executable paths available.

The default `disk_log` store refuses implicit repair and preserves idempotent receipts. `runtime/ledger_store.erl` dispatches to a store callback via `{StoreMod, StoreArg}` passed as the controller's second argument. The in-memory serializable simulator (`runtime/ledger_store_sim.erl`) takes `{Server, LedgerId, Capacity}`; opening increments an epoch and fences the previous owner (`{error, stale_epoch}`). The PostgreSQL adapter (`runtime/ledger_store_pg.erl`) takes `{Tx, BinaryLedgerId, Capacity}` where `Tx(Fun)` supplies a parameterized `Query(Sql, Params)` and returns after `COMMIT`.

Generate the store schema with `racket compiler/store-schema.rkt > generated/schema.sql` (or use `schema_pg.sql` from `compiler/q-compiler.rkt`, which includes `leases`, `ledger_state`, and `ledger_events`). The lease row is locked with `FOR UPDATE` before checking the epoch, and each event, unique command receipt, state, and selected worker is committed in the same transaction. Offline tests exercise both the in-memory simulator and a live ephemeral PostgreSQL instance via `sh checks/check-postgres.sh` (and `checks.postgres` in Nix), connecting `ledger_store_pg.erl` over an offline C99 `libpq` Erlang port (`runtime/pg_port.c` + `runtime/ledger_pg_port.erl`) to qualify atomic commits, idempotent retries, `command_id_conflict`, live v2 promotion with `SIGKILL` crash recovery, and two-controller split-brain epoch fencing directly against real PostgreSQL.

## Driving synthesis from an LLM harness

Run an external authoring loop against a working copy of a candidate spec and invoke the verifiers from the repository root:

```sh
racket compiler/compiler.rkt --json specs/ledger.json /tmp/ledger-build specs/ledger-policy.rkt
racket compiler/layout.rkt --json specs/checkout.json /tmp/checkout.css
racket compiler/q-compiler.rkt --json specs/q-schema.json specs/queries.json /tmp/queries-build
```

Use a fresh output directory for each attempt. Success produces JSON on stdout; failure produces one JSON diagnostic on stderr containing the stage, rule, transition, expression, reason, and concrete model where available. `compiler/cegis.rkt` supports `--query`, `--layout`, and ledger modes (with `--proposer mock` or `--proposer-cmd`), with unit tests covering automated 2-iteration repair of transfer overflow guards, missing `journal-sync` protocol steps, layout viewport overflows, tenant-isolation leaks, and Cosette query-optimization bag-equivalence violations. No model credentials or API calls are part of the build.

## Deterministic simulation and Solo5

The POSIX, deterministic simulation, and Solo5 backends share `worker/worker_app.c` and its generated `kernel.c`. The simulator (`worker/platform_dst.c`) uses in-memory frames, virtual time, seeded randomness, a volatile write buffer, and durable record bytes. `sh checks/check-dst.sh` runs 2,000 schedules across the v1/v2 workers, checking ranges, acknowledged history, receipts, rollout thresholds and version restoration, crash before and after flush, and torn-tail refusal. The self-test disables virtual sync and emits reproducible JSON. Run the DST executable with `--seed N --runs R` or `--replay-seed N`.

`sh checks/check-solo5.sh` compiles the worker freestanding against the vendored upstream Solo5 guest ABI (`worker/vendor/solo5/solo5.h`) and invokes `solo5_app_main` in `checks/solo5-mock.c`. Frames use EtherType `0x88b5`, a one-byte kind (`1=request`, `2=response`, `3=stop`), followed by big-endian signed 64-bit fields in the same order as the POSIX protocol. The host owns durable storage; the guest has no journal grant, and guest WAL sync fails closed because Solo5 provides no durable block flush. On Linux, `nix build --offline .#ledger-solo5` builds HVT and SPT images and installs `worker/solo5-run.sh` as `bin/solo5-run`.

## Layout

`compiler/layout.rkt` uses Rosette to maximize a feasible gap and verify the layout inequality for every declared viewport width in `specs/checkout.json`. `sh checks/check-layout.sh` independently parses the generated CSS via `checks/check-layout.rkt` and sweeps all integer viewports for box sizing, minimum tap height, and fit. The offline checker models geometry; real browser rendering and performance require empirical tests.
