# Tier 1.5: Lean 4 BEAM Proofs (`lynx/`)

This self-contained Mix project uses [`josevalim/lynx`](https://github.com/josevalim/lynx) to verify compiled BEAM modules (`ledger_rollout`, `ledger_ref`, `ledger_ref_v2`, pure `ledger_wire` helpers, and concurrent `ledger_ctl` + `ledger_store_sim`) directly in Lean 4's kernel.

## Prerequisites

- Erlang/OTP 27+ and Elixir 1.18+ (`nix develop .#lynx`)
- Racket + Rosette + Z3 (to generate `ledger_ref.erl` and `ledger_ref_v2.erl` into `lynx/generated/`)
- Lean 4 (`>= 4.36.0`) via [`elan`](https://github.com/leanprover/elan)

## Running

From the repository root:

```sh
sh checks/check-lynx.sh
```

`checks/check-lynx.sh`:

1. Compiles `specs/ledger.json` → `lynx/generated/ledger_ref.erl` and `specs/ledger-v2.json` → `lynx/generated/ledger_ref_v2.erl`, and stages `generated/ledger_rollout.erl` plus the pure `runtime/` modules into `lynx/generated/`.
2. Checks that `lynx/test/*.exs` contain zero `sorry`, zero `native_decide`, and zero custom `axiom` declarations.
3. Fetches `lynx` (if `lynx/deps/lynx` is not yet populated) and runs `LYNX_EXPORT=1 mix test` so Lean 4 checks every proof and exports elaborated proof artifacts for independent kernel checking.
4. Runs a negative mutation sanity check on `lynx/generated/ledger_rollout.erl` (breaking `Remaining =:= 1` and dropping `v2` on `migrate_promote`) and confirms verification fails.

## Note on Lynx API evolution

`josevalim/lynx` (`~> 0.2`) is actively evolving. After fetching dependencies (`cd lynx && mix deps.get`), inspect `lynx/deps/lynx/README.md` if Lean tactic names or `Lynx.Case` options change across commits.
