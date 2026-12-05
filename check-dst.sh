#!/bin/sh
set -eu
. ./check-native.sh
sanitized platform_dst.c -o "$out/dst"
for mode in --seed --replay-seed; do
  if "$out/dst" "$mode" 19 --selftest-fault > "$out/failure"; then exit 1; fi
  grep -Fx '{"seed":19,"step":0,"fault_injected":"disabled_sync","invariant_violated":"acknowledged_record_count"}' "$out/failure"
done
"$out/dst" --runs 2000

racket compiler.rkt ledger.json "$out" ledger-policy.rkt
mkdir -p "$out/v2"
racket compiler.rkt ledger-v2.json "$out/v2" ledger-policy.rkt
cc -std=c99 -Wall -Wextra -Werror -O2 -DLEDGER_MULTI -Dworker_app=worker_app_v2 -Dstep=step_v2 \
  -I"$out/v2" -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  -c worker_app.c -o "$out/v2.o"
sanitized -DLEDGER_MULTI platform_dst.c "$out/v2.o" -o "$out/dst-multi"
"$out/dst-multi" --runs 2000
if "$out/dst-multi" --replay-seed 19 --selftest-fault > "$out/failure"; then exit 1; fi
grep -Fx '{"seed":19,"step":0,"fault_injected":"disabled_sync","invariant_violated":"acknowledged_record_count"}' "$out/failure"
