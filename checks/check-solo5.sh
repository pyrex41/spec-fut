#!/bin/sh
# Solo5 ABI check: the guest (worker_app.c + platform_solo5.c) against
# checks/solo5-mock.c. The mock sends the probe frame from the harness
# sidecar's `probe` block and compares the whole reply frame with the expected
# one (compiler/harness-gen.rkt writes kir_probe.h; G2-12, G2-DESIGN F3).
#
# Steps (each must pass):
#   ledger    specs/ledger.json + specs/ledger.harness.json
#   negative  the same build with one expected probe word changed (in a scratch
#             copy of the sidecar) must FAIL: the comparison is not vacuous
#   rename    a scratch spec and sidecar with the state field `balances`
#             renamed builds and passes from the unedited worker/ and checks/
#             sources, and the scratch kir_abi.h names no `balances` (the
#             name-genericity control asked for by the G1 critic)
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# build <dir> <spec> <sidecar>: compile, generate kir_probe.h, build the mock.
build() {
  mkdir -p "$1"
  r=$(racket compiler/compiler.rkt --json --module ledger_ref "$2" "$1" specs/ledger-policy.rkt)
  [ "$r" = '{"ok":true}' ] || { echo "FAIL solo5: $2 does not compile: $r"; exit 1; }
  racket compiler/harness-gen.rkt "$2" "$3" "$1/harness"
  [ -f "$1/harness/kir_probe.h" ] || { echo "FAIL solo5: $3 has no probe block"; exit 1; }
  cc -std=c99 -Wall -Wextra -Werror -ffreestanding -I"$1" -Iworker -c worker/worker_app.c -o "$1/worker.o"
  cc -std=c99 -Wall -Wextra -Werror -ffreestanding -DLEDGER_SOLO5_BLOCK -I"$1" -Iworker -c worker/platform_solo5.c -o "$1/solo5.o"
  cc -std=c99 -Wall -Wextra -Werror -I"$1" -I"$1/harness" -Iworker checks/solo5-mock.c "$1/worker.o" "$1/solo5.o" -o "$1/mock"
}

# ledger
build "$out/l" specs/ledger.json specs/ledger.harness.json
"$out/l/mock"

# negative: the shipped probe's expected balances[1] = 7 becomes 8.
racket -l racket/base -l json -e '
(define h (call-with-input-file "specs/ledger.harness.json" read-json))
(define p (hash-ref h (quote probe)))
(unless (equal? (hash-ref p (quote out)) (hasheq (quote balances) (list (list 1 7))))
  (error "negative: the shipped probe changed; update this control"))
(call-with-output-file (vector-ref (current-command-line-arguments) 0)
  (lambda (o) (write-json (hash-set h (quote probe) (hash-set p (quote out) (hasheq (quote balances) (list (list 1 8))))) o)))' \
  "$out/wrong.harness.json"
build "$out/n" specs/ledger.json "$out/wrong.harness.json"
if "$out/n/mock" > "$out/n.log" 2>&1; then
  echo "FAIL solo5: the mock accepted a wrong expected probe word (vacuous comparison)"; exit 1
fi
grep -q '^FAIL probe: reply word 1 differs' "$out/n.log" \
  || { echo "FAIL solo5: the wrong probe failed for another reason: $(head -3 "$out/n.log")"; exit 1; }
echo "  negative: a wrong expected probe word fails the mock"

# rename: `balances` -> `vault` in scratch copies of the spec and the sidecar.
sed 's/"balances"/"vault"/g' specs/ledger.json > "$out/renamed.json"
sed 's/"balances"/"vault"/g' specs/ledger.harness.json > "$out/renamed.harness.json"
if grep -q '"balances"' "$out/renamed.json" "$out/renamed.harness.json"; then
  echo "FAIL solo5: the scratch rename left a balances"; exit 1
fi
grep -q '"vault"' "$out/renamed.harness.json" || { echo "FAIL solo5: the sidecar rename renamed nothing"; exit 1; }
build "$out/r" "$out/renamed.json" "$out/renamed.harness.json"
grep -q '^#define ABI_vault_OFF ' "$out/r/kir_abi.h" \
  || { echo "FAIL solo5: the renamed kir_abi.h has no ABI_vault_OFF"; exit 1; }
if grep -qw balances "$out/r/kir_abi.h" "$out/r/harness/kir_probe.h"; then
  echo "FAIL solo5: the renamed build still names balances"; exit 1
fi
"$out/r/mock" > "$out/r.log"
echo "  rename: balances -> vault builds and passes with no source edit"
