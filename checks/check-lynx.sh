#!/bin/sh
set -eu

for tool in racket mix lean; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "error: required tool '$tool' not found on PATH." >&2
    echo "hint: enter 'nix develop .#lynx' for Erlang/Elixir/Racket/Z3 and install Lean >= 4.36.0 via elan." >&2
    exit 1
  fi
done

# 1. Static proof hygiene check: zero sorry, zero native_decide, zero custom axioms.
if grep -rnE '\b(sorry|native_decide|axiom)\b' lynx/test/*.exs; then
  echo "error: forbidden proof shortcut (sorry / native_decide / axiom) found in lynx/test/" >&2
  exit 1
fi

tmp=$(mktemp -d)
staged="lynx/generated"
cleanup() {
  rm -rf "$tmp"
  if [ -f "$staged/ledger_rollout.erl.orig" ]; then
    mv "$staged/ledger_rollout.erl.orig" "$staged/ledger_rollout.erl"
  fi
}
trap cleanup EXIT

# 2. Generate fresh ledger_ref.erl and ledger_ref_v2.erl and stage pure Erlang sources into lynx/generated/.
mkdir -p "$tmp/v1" "$tmp/v2" "$staged"
racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$tmp/v1" specs/ledger-policy.rkt
racket compiler/compiler.rkt --module ledger_ref_v2 specs/ledger-v2.json "$tmp/v2" specs/ledger-policy.rkt

rm -f "$staged"/*.erl "$staged"/*.orig
cp "$tmp/v1/ledger_ref.erl" "$staged/ledger_ref.erl"
cp "$tmp/v2/ledger_ref_v2.erl" "$staged/ledger_ref_v2.erl"
cp generated/ledger_rollout.erl "$staged/ledger_rollout.erl"
cp runtime/ledger_ctl.erl runtime/ledger_wire.erl runtime/ledger_store.erl \
   runtime/ledger_store_sim.erl runtime/ledger_transport_port.erl "$staged/"

# 3. Fetch Lynx dependency if needed and run full Lean 4 verification with LYNX_EXPORT=1.
(
  cd lynx
  if [ ! -d deps/lynx ]; then
    mix deps.get
  fi
  LYNX_EXPORT=1 mix test
)

# 4. Negative mutation sanity checks on ledger_rollout.erl: broken rollout code MUST fail proof.
cp "$staged/ledger_rollout.erl" "$staged/ledger_rollout.erl.orig"

# Mutation A: promote early (Remaining =:= 1 -> Remaining =:= 2)
sed 's/Remaining =:= 1/Remaining =:= 2/g' "$staged/ledger_rollout.erl.orig" > "$staged/ledger_rollout.erl"
if (cd lynx && mix test test/ledger_rollout_proof_test.exs >/dev/null 2>&1); then
  echo "error: mutation A (early promotion Remaining =:= 2) unexpectedly passed Lynx verification!" >&2
  exit 1
fi

# Mutation B: silent downgrade on migrate_promote (drop v2 -> v1)
sed 's/Threshold, Mode, v2/Threshold, Mode, v1/g' "$staged/ledger_rollout.erl.orig" > "$staged/ledger_rollout.erl"
if (cd lynx && mix test test/ledger_rollout_proof_test.exs >/dev/null 2>&1); then
  echo "error: mutation B (dropped v2 on migrate_promote) unexpectedly passed Lynx verification!" >&2
  exit 1
fi

mv "$staged/ledger_rollout.erl.orig" "$staged/ledger_rollout.erl"
echo "PASS Lynx Tier 1.5 BEAM proofs (rollout, ledger_ref/v2, concurrent ledger_ctl) + 2 negative mutations rejected"
