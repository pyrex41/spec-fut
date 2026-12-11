#!/bin/sh
set -eu
. ./checks/check-native.sh
mkdir -p "$out/v2"
racket compiler/compiler.rkt --module ledger_ref_v2 specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt
# v1 and v2 are linked into one binary. Every kernel.c symbol is static since
# the cutover (G1-12), so only worker_app needs renaming; -Dstep=step_v2 is kept
# and is harmless (no kernel.c or worker_app.c token is `step`).
cc -std=c99 -Wall -Wextra -Werror -O2 -Dworker_app=worker_app_v2 -Dstep=step_v2 \
  -I"$out/v2" -Iworker -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  -c worker/worker_app.c -o "$out/v2.o"
v2_globals=$(${NM:-nm} -g "$out/v2.o" | awk 'NF >= 3 && $2 ~ /^[A-TV-Z]$/ { print $3 }' | sed 's/^_//')
[ "$v2_globals" = worker_app_v2 ] || { echo "FAIL v2.o global symbols: '$v2_globals' (want only worker_app_v2)" >&2; exit 1; }
echo "PASS v2.o defines only worker_app_v2"
# The DST event draws and migration predicate come from the harness sidecar
# (G2-11): compiler/harness-gen.rkt writes kir_dst.h, which platform_dst.c includes.
racket compiler/harness-gen.rkt specs/ledger.json specs/ledger.harness.json "$out/harness"
sanitized -I"$out/harness" worker/platform_dst.c "$out/v2.o" -o "$out/dst"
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

# G2-18 (G2-DESIGN §9 acceptance 2): the same simulator built from the ledger
# re-expressed in the K-IR v2 language (specs/ledger.k2.json active,
# specs/ledger-v2.k2.json candidate, kir_dst.h generated from ledger.k2.json and
# the same sidecar) gives the same golden digest.
k2="$out/k2"
mkdir -p "$k2/v1" "$k2/v2"
racket compiler/compiler.rkt --module ledger_ref specs/ledger.k2.json "$k2/v1" specs/ledger-policy.rkt
racket compiler/rollout-compiler.rkt "$k2/v1"
racket compiler/compiler.rkt --module ledger_ref_v2 specs/ledger-v2.k2.json "$k2/v2" specs/ledger-policy.rkt
racket compiler/harness-gen.rkt specs/ledger.k2.json specs/ledger.harness.json "$k2/harness"
cc -std=c99 -Wall -Wextra -Werror -O2 -Dworker_app=worker_app_v2 -Dstep=step_v2 \
  -I"$k2/v2" -Iworker -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  -c worker/worker_app.c -o "$k2/v2.o"
cc -std=c99 -Wall -Wextra -Werror -O2 -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  -I"$k2/v1" -I"$k2/harness" -Iworker worker/worker_app.c worker/platform_dst.c "$k2/v2.o" -o "$k2/dst"
"$k2/dst" --digest --seed 1 --runs 2000 > "$k2/digest"
cat "$k2/digest"
grep -Eqx 'PASS 2000 deterministic schedules' "$k2/digest"
sh checks/check-golden.sh digest checks/golden/dst.digest "$k2/digest"
echo "PASS k2 dst: specs/ledger.k2.json + ledger-v2.k2.json give the golden digest"
