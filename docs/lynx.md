# Lean 4 BEAM Proofs (`lynx/`)

The self-contained Mix project in `lynx/` adds **Tier 1.5 formal verification** on compiled Erlang/BEAM bytecode using [`josevalim/lynx`](https://github.com/josevalim/lynx). Where Tier 1 checks Racket ASTs (`compiler/kir-verify.rkt`) and finite Maude rollout thresholds (`K = 1, 2, 5`), Tier 1.5 lifts compiled `.beam` files directly into Lean 4—checking unbounded `K > 0` rollout invariants, generated `ledger_ref`/`ledger_ref_v2` translation validation, and exhaustive OTP message-passing interleavings in Lean's kernel with zero `sorry`, zero `native_decide`, and zero custom axioms.

## Quick start

Tier 1.5 stays completely isolated inside `lynx/` and never touches or slows down the 9 offline checks in `nix flake check --offline`.

```sh
nix develop .#lynx        # provides Erlang, Elixir, Racket, and Z3
# install Lean >= 4.36.0 via elan if not already on PATH
sh checks/check-lynx.sh   # stages BEAM targets, runs LYNX_EXPORT=1 mix test, checks 2 mutations fail
```

`checks/check-lynx.sh` runs four stages automatically:

1. Compiles fresh `ledger_ref.erl` (`specs/ledger.json`) and `ledger_ref_v2.erl` (`specs/ledger-v2.json`), and stages `generated/ledger_rollout.erl` plus the pure `runtime/` modules into `lynx/generated/`.
2. Rejects any `sorry`, `native_decide`, or custom `axiom` in `lynx/test/*.exs`.
3. Fetches `josevalim/lynx` if needed and runs `LYNX_EXPORT=1 mix test` inside `lynx/` so Lean 4 checks every law and exports elaborated proofs for independent kernel verification.
4. Mutates `lynx/generated/ledger_rollout.erl` twice (early promotion `Remaining =:= 2` and silent `v2 -> v1` downgrade) and asserts both broken builds fail verification.

## Deliverable 1: Unbounded `K > 0` rollout proofs

`lynx/test/ledger_rollout_proof_test.exs` proves five universal laws directly on compiled `:ledger_rollout` (`step/2`) for all arbitrary integer thresholds `K > 0`:

| Law | Property proved on compiled `ledger_rollout.beam` |
| --- | --- |
| `step_total` | Every valid 8-tuple state and rollout signal returns `{Cmd, NextState}` without raising |
| `no_early_promotion` | From `shadow` with `Remaining > 1`, `shadow_match` never promotes and never sets `Active = candidate` |
| `exact_promotion_evidence` | Whenever `step/2` returns `commit_promote_and_close_old`, `Evidence = Threshold > 0`, `Active = Persisted = candidate`, `Phase = idle` |
| `monotonic_v2_and_persisted` | Once `Active = candidate`, `Persisted = candidate`, `Version = v2`, every signal (including crashes and aborts) preserves all three |
| `abort_safety` | `shadow_mismatch` and `shadow_exit` from `shadow` always return `{close_shadow, Next}` with `Phase = idle`, `Remaining = 0`, and `Active`/`Persisted`/`Version` unchanged |

```elixir
law no_early_promotion(active, remaining, persisted, evidence, threshold, mode, version),
  requires:
    valid_state?({active, :shadow, remaining, persisted, evidence, threshold, mode, version}) and
      remaining > 1,
  expects:
    (case :ledger_rollout.step(
            {active, :shadow, remaining, persisted, evidence, threshold, mode, version},
            :shadow_match
          ) do
       {cmd, {next_active, :shadow, next_rem, next_persisted, _, _, _, _}} ->
         cmd === :commit_event and next_rem === remaining - 1 and
           next_active === active and next_persisted === persisted
       _ -> false
     end),
  proof: ~LEAN"""
  grind
  """
```

## Deliverable 2: Compiled `ledger_ref` translation validation

`compiler/kir-verify.rkt` proves arithmetic and conservation on the Racket AST before emitting Erlang. `lynx/test/ledger_ref_proof_test.exs` closes the Erlang codegen gap by proving invariants directly on compiled `:ledger_ref.step/6` and `:ledger_ref_v2.step/6` for all valid 4-account balance tuples (`0 <= Bi <= INT64_MAX`), flag tuples (`Fi in {0, 1}`), and signed 64-bit inputs:

| Law | Target module | Guarantee |
| --- | --- | --- |
| `ref_step_total_and_invariant` | `:ledger_ref` | Total return `{NB, NF, Tag}` preserving balance bounds, `{0, 1}` flags, and `Tag in {-1, 0, 1, 2, 3}` |
| `ref_transfer_conservation` | `:ledger_ref` | For `Event = 2`, `sum(NB) = sum(B)` unconditionally (accepted or rejected) |
| `ref_deposit_withdraw_delta_and_reject` | `:ledger_ref` | Rejection leaves `(B, F)` unchanged; deposit adds `Amount` within `INT64_MAX`; withdraw subtracts `Amount` only when source account is unfrozen |
| `ref_v2_step_total_and_invariant` | `:ledger_ref_v2` | Total return preserving all state invariants on the v2 worker oracle |
| `ref_v2_transfer_cap_refinement` | `:ledger_ref_v2` | For `Event = 2` and `Amount > 100`, always rejects unchanged with `Tag = -1` |
| `wire_migrate_v1_to_v2_preserves` | `:ledger_wire` | `migrate_v1_to_v2/2` preserves 4-account balance and flag tuples |
| `wire_valid_event_bounds` | `:ledger_wire` | `valid_event/2` accepts iff all 4 event components lie in signed 64-bit range |

## Deliverable 3: Concurrent OTP verification & transport seam

To let Lynx reason over real `runtime/ledger_ctl.erl` and `runtime/ledger_store_sim.erl` without OS ports, worker I/O is isolated behind a tiny transport callback seam:

| Transport module | Location | Mechanism |
| --- | --- | --- |
| `ledger_transport_port` | `runtime/ledger_transport_port.erl` | Default production backend wrapping `open_port`, `port_command`, `port_close`, and `logger:notice` |
| `ledger_transport_proc` | `lynx/lib/ledger_transport_proc.erl` | Pure monitored Erlang process backend supporting `v1`, `v2`, `mismatch`, `crash_on_call`, `crash_immediately`, and `timeout` |

`ledger_ctl:init/1` defaults to `ledger_transport_port` for `init(Path)` and `init({Path, Store})` (leaving all existing OTP tests unchanged) and accepts `{WorkerSpec, Store, Transport}` for pure BEAM injection.

`lynx/test/ledger_ctl_concurrent_proof_test.exs` verifies four concurrent OTP scenarios across every process interleaving, exit signal, and message ordering:

| Scenario | Mode | What it proves |
| --- | --- | --- |
| `split_brain_epoch_fencing` | `expects:` | Once Controller B opens epoch 2 on `ledger_store_sim`, Controller A (epoch 1) always fails with `{error, stale_epoch}`, stops cleanly (`normal`), and durable balances reflect only valid epoch-ordered commits |
| `idempotent_retry_and_conflict` | `expects:` | Replaying `CmdId` applies the deposit at most once; reusing `CmdId` with a different payload always returns `command_id_conflict` |
| `shadow_crash_isolation` & `shadow_mismatch_isolation` | `expects:` | Whether a shadow worker crashes before or during a live deposit or returns a wrong tuple, the active worker still returns the exact `ledger_ref` result, durable state stays uncorrupted, and `shadow` resets to `none` |
| `valid_live_promotion_reachable` | `reaches:` | A healthy candidate matching 2 consecutive deposits reaches `Active = candidate`, `Persisted = candidate`, `Phase = idle`, `Evidence = 2` |

## What stays outside Lynx

Lynx verifies pure compiled BEAM code and OTP message-passing concurrency. Everything crossing OS or external-library boundaries stays outside Lynx and is qualified by the offline checks documented in [Proof Boundaries & TCB](boundaries.md):

* **OS ports & C99 workers:** `runtime/ledger_transport_port.erl`, `worker/worker_app.c`, `worker/platform_posix.c`, `worker/platform_dst.c`, and `worker/platform_solo5.c`.
* **External storage engines:** `disk_log` (`ledger_store_journal.erl`) and PostgreSQL / `libpq` (`ledger_store_pg.erl`, `runtime/pg_port.c`).
* **String/binary wire codec BIFs:** `ledger_wire:encode/3` and `ledger_wire:decode/2` (`io_lib:format` / `binary_to_integer`).
