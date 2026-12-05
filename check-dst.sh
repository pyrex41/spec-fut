#!/bin/sh
set -eu
. ./check-native.sh
sanitized platform_dst.c -o "$out/dst"
for mode in --seed --replay-seed; do
  if "$out/dst" "$mode" 19 --selftest-fault > "$out/failure"; then exit 1; fi
  grep -Fx '{"seed":19,"step":0,"fault_injected":"disabled_sync","invariant_violated":"acknowledged_record_count"}' "$out/failure"
done
"$out/dst" --runs 2000
