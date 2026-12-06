#!/bin/sh
set -eu
. ./checks/check-native.sh
mkdir -p "$out/v2"
racket compiler/compiler.rkt specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt
cc -std=c99 -Wall -Wextra -Werror -O2 -Dworker_app=worker_app_v2 -Dstep=step_v2 \
  -I"$out/v2" -Iworker -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  -c worker/worker_app.c -o "$out/v2.o"
sanitized worker/platform_dst.c "$out/v2.o" -o "$out/dst"
for mode in --seed --replay-seed; do
  if "$out/dst" "$mode" 19 --selftest-fault > "$out/failure"; then exit 1; fi
  grep -Fx '{"seed":19,"step":0,"fault_injected":"disabled_sync","invariant_violated":"acknowledged_record_count"}' "$out/failure"
done
"$out/dst" --runs 2000
# Reply digest over the pinned seeds 1..2000 (harness only; see platform_dst.c --digest).
"$out/dst" --digest --seed 1 --runs 2000 > "$out/digest"
cat "$out/digest"
grep -Eqx 'PASS 2000 deterministic schedules' "$out/digest"
grep -Eqx 'DIGEST fnv1a64 [0-9a-f]{16} seed 1 runs 2000 shadow_disagreements [0-9]+' "$out/digest"
sh checks/check-golden.sh digest checks/golden/dst.digest "$out/digest"
