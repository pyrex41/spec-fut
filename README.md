# Ledger projection

The compiler elaborates a guarded ledger specification to checked core expression trees. Rosette checks each tree independently of the user-extensible sequent rules, and deterministic emitters generate C99 and LFE. OTP owns worker processes, receipts, and durable commits. The native worker has no mutable application state or journal authority of its own.

## Build and qualify

With the locked Nix inputs and build dependencies available locally:

```sh
nix flake check --offline
nix build --offline
nix build --offline .#checkout
```

The default package contains the four-account worker. The legacy scalar worker remains available as `ledger-worker-legacy`. The checkout package contains CSS. Six independently cached checks cover the compiler, rollout model, deterministic simulation, ledger/OTP, CSS and the Solo5 ABI. With Racket, Rosette, Z3, Maude, LFE, Erlang and a C99 compiler on PATH, run `./check.sh`. Darwin 27 uses UBSan because the pinned ASan runtime hangs during initialization; Linux uses ASan and UBSan.

## Account semantics and proof boundary

`ledger.json` declares account capacity and rows containing an event name, guard, successor balance array, successor frozen array, conservation contract and effect sequence. Row indexes identify events and accepted outputs. The order is deposit (0), withdraw (1), transfer (2), freeze (3). Rejection preserves state and returns tag -1. Balances are signed 64-bit nonnegative integers, flags are 0 or 1, and account indices are zero-based. The native worker accepts rows of whitespace-separated integers in the order balances, flags, event, from, to, amount. Responses contain balances, flags and tag. The scalar specification is preserved as `ledger-legacy.json`.

The trusted core verifies array indexes and values, every arithmetic node under its path condition, successor ranges, and the exact mathematical conservation or credit/debit delta. From an initial zero state, inductive total supply stays within INT64_MAX. The local arithmetic proof domain also admits independently valid account balances whose mathematical total exceeds INT64_MAX. This requires explicit destination overflow safety even for transfers; it does not enlarge the reachable supply invariant. Both transfer mutations are rejected with concrete counterexamples. Rule names identify failed custom obligations. The compiler checks concrete tree shape and fresh verification conditions independently of the elaborating rule.

A named transaction progresses through begin, journal-append, journal-sync and commit, or aborts from a live state. Tokens must be consumed. This proves the declared sequence, while OTP tests exercise actual durable event ordering. The exact C and LFE emissions are tested against the concrete interpreter over 10,000 inputs. The compiler, emitted code, native compiler, OTP and operating system define the execution boundary; no end-to-end machine-code proof is claimed.

## Rollout, migration and recovery

`rollout-spec.rkt` declares simultaneous state updates, guarded signals and commands. The compiler emits the Maude model, pure `ledger_rollout.lfe` and C rollout header. The finite Maude model checks no early promotion, successful equiv and migrate promotion, no downgrade after migration and recovery after abort at thresholds 1, 2 and 5. Negative mutations qualify the model checks.

Start a four-account journal-backed ledger with `ledger_sup:start_link(WorkerPath, JournalPath, 4)`. Identified commands use `{event, BinaryCommandId, Event, From, To, Amount}`. Identical retries return their original receipt; payload changes return `command_id_conflict`. Omit the ID for non-idempotent commands. The scalar two-argument supervisor entry and old journal entries remain supported.

`{upgrade, Path, K}` shadows an equivalent worker against the current reference. `{upgrade_migrate, Path, K}` shadows v2 against its own reference on migrated state. The example v2 caps transfers at 100 and preserves the array schema. Its migration is the identity on valid account state. During shadowing, v1 continues serving and committing its own results. Promotion persists the triggering v1 receipt, post-event state, v2 path, version and match evidence in one synced journal record. The next request uses v2. Recovery restores the selected worker and reference version. Keep immutable executable paths available. This demonstration covers a behavior change with unchanged state shape; arbitrary schema changes require an explicit verified migrator.

The default disk_log store refuses repair and preserves idempotent receipts. `ledger_store` dispatches to a store callback via `{StoreMod, StoreArg}` passed as the controller's second argument. The in-memory serializable simulator takes `{Server, LedgerId, Capacity}`; opening increments an epoch and immediately fences the previous owner. A stale controller receives `{error,stale_epoch}` and stops. The PostgreSQL adapter takes `{Tx, BinaryLedgerId, Capacity}`. `Tx(Fun)` supplies a parameterized `Query(Sql, Params)` and returns after COMMIT; normalize driver results to `{rows, Rows}` or `{updated, Count}`, use SQL NULL for the atom null, and raise on errors so the transaction rolls back. See `ledger_store_pg.erl` for the query contract.

Generate the SQL schema with `racket store-schema.rkt > schema.sql` and apply it to a provisioned database. The lease row is locked with FOR UPDATE before checking the epoch, and each event, unique command receipt, state and selected worker is committed in the same transaction. Offline tests exercise the simulator's two-controller split brain and the adapter's query contract using a transactional callback emulator. `./check-pg.sh` optionally checks the schema and receipt constraint in a private real PostgreSQL instance. A production epgsql/pgo runner, real service failover and database durability remain deployment qualifications.

## Driving synthesis from an LLM harness

Run Pi, Codex or OpenCode as the outer authoring loop. Give it the intended behavior, acceptance examples and a working copy of the candidate. The harness edits that copy and invokes the verifier from the repository root:

```sh
racket compiler.rkt --json ledger.json /tmp/ledger-build ledger-policy.rkt
racket layout.rkt --json checkout.json /tmp/checkout.css
```

Use a fresh output directory for each attempt. Success produces JSON on stdout; failure produces one JSON diagnostic on stderr containing the stage, rule, transition, expression, reason and concrete model where available. Keep acceptance examples and contracts fixed while repairing candidates. The harness can repeat the verifier and run `./check.sh` before committing. The regression script checks missing distinct-account and destination guards, inspects their concrete models and restores only the missing guard. No model credentials or API calls are part of the build. The original deterministic `cegis.rkt --proposer mock` regressions remain available for the scalar and layout candidates.

## Deterministic simulation and Solo5

The POSIX, deterministic simulation and Solo5 backends share worker_app.c and its generated kernel. The simulator uses in-memory frames, virtual time, seeded randomness, a volatile write buffer and durable record bytes. CI runs 2,000 schedules for the legacy worker and 2,000 for the multi-account v1/v2 workers. It checks ranges, acknowledged history, receipts, rollout thresholds and version restoration, crash before and after flush, and torn-tail refusal. The self-test disables virtual sync and emits reproducible JSON. Run the DST executable with `--seed N --runs R` or `--replay-seed N`.

`check-solo5.sh` compiles the worker freestanding against the vendored upstream Solo5 guest ABI and invokes `solo5_app_main` in a mock tender. The manifest grants a network device named service. Frames use EtherType 0x88b5, a one-byte kind (1=request, 2=response, 3=stop), followed by big-endian signed 64-bit fields in the same order as the POSIX protocol. Use a private point-to-point link. The host owns durable storage; the guest has no journal grant. The Solo5 ABI has no block flush operation, so guest WAL operations fail closed rather than report durability.

On Linux, `nix build --offline .#ledger-solo5` builds HVT and SPT images using the pinned nixpkgs Solo5 toolchain when its dependencies are available. `solo5-run.sh IMAGE EXISTING_TAP_INTERFACE` starts the selected tender. The embedded manifest declares the network device for Albatross deployment. Actual tender execution, host-side raw Ethernet transport integration and hardware isolation are distinct from the mock ABI qualification.

## Layout

Rosette maximizes a feasible gap and checks the layout inequality for every declared viewport width. `./check-layout.sh` independently parses generated CSS and sweeps all integer viewports for box sizing, minimum tap height and fit. With Playwright and Chromium installed locally, run `node scripts/check-browser-layout.mjs checkout.json result/checkout.css` after building the CSS package. The offline checker models geometry; real browser rendering and performance require empirical tests.
