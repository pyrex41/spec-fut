# Rollout & Fenced Stores (`T-IR`)

Zero-downtime worker upgrades and version migrations are controlled by a single declarative state machine in `specs/rollout-spec.rkt`. `compiler/rollout-compiler.rkt` compiles that spec into three synchronized artifacts—a Maude formal model, a plain Erlang state machine for OTP, and a C99 header for deterministic simulation—so the exact same transition rules are model-checked, simulated, and executed in production.

## Single source of truth (`specs/rollout-spec.rkt`)

Each row in `specs/rollout-spec.rkt` defines `(label signal required-phase guard simultaneous-updates host-command)`:

```racket
(define fields '(active phase remaining persisted evidence threshold mode version))
(define policy
  '((upgrade upgrade idle (> k 0)
      ((phase shadow) (remaining k) (threshold k) (mode equiv)) start_shadow)
    (upgrade_migrate upgrade_migrate idle (and (> k 0) (= version v1))
      ((phase shadow) (remaining k) (threshold k) (mode migrate)) start_shadow)
    (shadow_match shadow_match shadow (> remaining 1)
      ((remaining (- remaining 1))) commit_event)
    (shadow_promote shadow_match shadow (and (= remaining 1) (= mode equiv))
      ((active candidate) (persisted candidate) (phase idle) (remaining 0)
       (evidence (+ (- threshold remaining) 1))) commit_promote_and_close_old)
    (migrate_promote shadow_match shadow (and (= remaining 1) (= mode migrate))
      ((active candidate) (persisted candidate) (phase idle) (remaining 0)
       (evidence (+ (- threshold remaining) 1)) (version v2)) commit_promote_and_close_old)
    (shadow_mismatch shadow_mismatch shadow true ((phase idle) (remaining 0) (mode equiv)) close_shadow)
    (shadow_exit shadow_exit shadow true ((phase idle) (remaining 0) (mode equiv)) close_shadow)
    (active_crash_restart active_crash_restart any true
      ((active persisted) (phase idle) (remaining 0) (threshold evidence) (mode equiv)) stop_active)
    (event event idle true () commit_event)))
```

Compile and check parity with checked-in artifacts:

```sh
sh checks/check-rollout.sh
```

| Generated artifact | Target | Purpose |
| --- | --- | --- |
| `generated/rollout.maude` | Maude | Exhaustive reachability model checking at `K = 1, 2, 5` |
| `generated/ledger_rollout.erl` | Erlang/OTP | Live upgrade state transitions inside `runtime/ledger_ctl.erl` |
| `rollout.h` (build dir) | C99 | Inline `rollout_step(...)` executed by `worker/platform_dst.c` |

## Six Maude reachability properties

`checks/check-rollout.sh` invokes `maude` on `generated/rollout.maude` and searches the entire reachable state space at shadow thresholds `K = 1`, `K = 2`, and `K = 5` for counterexamples to six invariants (every search must return `No solution`):

1. **No premature promotion:** `active` never becomes `candidate` while `evidence < threshold`.
2. **Crash persistence:** After `active_crash_restart`, `active == persisted` and `phase == idle`.
3. **No unpersisted active candidate:** `active == candidate` implies `persisted == candidate`.
4. **Shadow abort safety:** `shadow_mismatch` or `shadow_exit` always returns to `idle` without promoting.
5. **Monotonic version migration:** `version == v2` only occurs after a full `migrate` shadow run (`evidence == threshold` and `persisted == candidate`), and never regresses to `v1`.
6. **Clean idle invariant:** In `idle`, `remaining == 0` and `mode == equiv`.

## Live equivalence vs. version migration

`runtime/ledger_ctl.erl` exposes two upgrade calls to operators:

```erlang
%% 1. Equivalence rollout (same semantics, e.g. newly compiled worker binary)
ok = ledger_ctl:upgrade(Ctl, CandidateWorkerPath, 3).

%% 2. Behavioral migration (v1 -> v2, e.g. specs/ledger-v2.json transfer cap <= 100)
ok = ledger_ctl:upgrade_migrate(Ctl, V2WorkerPath, 3).
```

During `shadow` phase, every incoming command is dispatched to both the active worker and the candidate worker:

* In **`equiv` mode**, the candidate's output frame must match the active worker byte-for-byte on `K` consecutive commands. Any mismatch, timeout, or candidate crash closes the shadow worker and keeps the active worker serving without interruption.
* In **`migrate` mode**, `ledger_ctl` checks the candidate against the declared v1-to-v2 compatibility relation (`specs/ledger-v2.json` adds a transfer cap of `100` while preserving all v1 post-states as valid v2 pre-states). During shadow runs, v1 commits remain authoritative; on the `K`-th match, `commit_promote_and_close_old` durably records the promotion and version `v2` in the same atomic commit, closes the old worker, and serves subsequent requests from the `v2` worker.

## Pluggable `ledger_store` backends

`runtime/ledger_store.erl` isolates durability behind a 3-callback Erlang behaviour (`open/1`, `commit/6`, `close/1`):

```erlang
-callback open(term()) -> {term(), term(), term(), map(), term()}.
-callback commit(term(), term(), tuple(), tuple(), map(), term()) ->
    {ok, map()} | {error, term()}.
-callback close(term()) -> term().
```

Three store implementations share this exact contract and pass the same recovery and idempotency test suites (`checks/ledger_store_check.erl`, `checks/ledger_migration_check.erl`, `checks/ledger_pg_check.erl`):

| Backend module | Storage engine | Intended use |
| --- | --- | --- |
| `ledger_store_journal` | Erlang `disk_log` + `ledger_journal.erl` | Default single-node durable WAL with torn-tail refusal |
| `ledger_store_sim` | In-memory fault-injectable store | Fast OTP crash, retry, and migration unit tests |
| `ledger_store_pg` | PostgreSQL via `ledger_pg_port.erl` + `runtime/pg_port.c` | Multi-controller durable storage with fencing epochs |

## Split-brain fencing in PostgreSQL

When running `ledger_store_pg`, two controllers could briefly believe they are both primary during a network partition or slow restart. `ledger_store_pg` prevents split-brain corruption at the database level:

1. On `open/1`, the new controller atomically increments the monotonic `epoch` column in `leases` (`UPDATE leases SET epoch = $2 WHERE ledger_id = $1`).
2. On every `commit/6`, `runtime/pg_port.c` opens a PostgreSQL transaction, locks the lease row with `SELECT epoch FROM leases WHERE ledger_id = $1 FOR UPDATE`, and verifies `current_epoch == my_epoch`.
3. If a newer controller has taken over, the stale controller's `commit` rolls back immediately and returns `{error, stale_epoch}` without writing a single ledger row or receipt.

`checks/check-postgres.sh` verifies this end-to-end against an offline ephemeral PostgreSQL instance (`checks/ledger_pg_check.erl`): controller A opens epoch 1, commits, controller B opens epoch 2, controller A attempts a stale commit and receives `{error, stale_epoch}`, and controller B continues committing cleanly with idempotent command-ID receipts intact.

## Unbounded Lean 4 BEAM proofs (`lynx/`)

While `generated/rollout.maude` exhaustively checks `K = 1, 2, 5` offline, the optional self-contained Mix project in `lynx/` uses `josevalim/lynx` to verify compiled BEAM bytecode directly in Lean 4:

* **Unbounded `K > 0` rollout proofs (`lynx/test/ledger_rollout_proof_test.exs`):** proves totality, no early promotion, exact promotion evidence, monotonic `v2` & persisted worker, and abort safety directly on compiled `ledger_rollout.beam` for all `K > 0`.
* **Worker transport seam (`runtime/ledger_transport_port.erl` + `lynx/lib/ledger_transport_proc.erl`):** `ledger_ctl:init/1` defaults to OS ports (`ledger_transport_port`) and accepts a pure OTP process transport (`ledger_transport_proc`) so `lynx/test/ledger_ctl_concurrent_proof_test.exs` can exhaustively verify split-brain epoch fencing, idempotent retries, shadow crash/mismatch isolation, and live 2-match promotion reachability (`reaches:`) across every BEAM interleaving.

Run `nix develop .#lynx` (with Lean `>= 4.36.0` via `elan`) followed by `sh checks/check-lynx.sh`.
