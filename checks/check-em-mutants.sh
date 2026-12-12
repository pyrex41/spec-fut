#!/bin/sh
# EM must-fail suite (G2-DAG G2-29; G2-DESIGN §5.3, Critic C10/C11; G2S-DAG G2-29 row).
# Run by the `kir` check from the source root; the source tree is never written to.
#
# The effect-port judgments are effect-sig.rkt (port records, request-slot obligations)
# and protocol-rules.rkt (the transaction/emit token judgment). Their catchers are the
# unit tests of compiler/effect-sig.rkt, compiler/protocol-rules.rkt and
# compiler/test-fixtures/effect-sig-test.rkt (the kir-verify leg: EM-04, EM-05).
#
# Procedure: compiler/, specs/ and lang/ are copied to one scratch tree and the three
# modules compiled once (raco make); every test must pass there. Then, for each mutant, a
# fresh copy of that tree (and of its compiled files) gets ONE patch from checks/mutants/ with `patch -p1 -F0 -N`
# (no fuzz: a patch that no longer applies exactly is a harness error, not a pass), is
# recompiled (only the patched module and its dependents), and the tests run under a
# timeout. A mutant is KILLED when the tests fail AND a failing message names its id
# (each must-fail test case carries the id), so an unrelated breakage does not count.
# emnoop.patch, a comment-only change, must be NOT KILLED (control of the controls).
# The suite fails unless every EM mutant is KILLED and emnoop is NOT KILLED.
#
#   mutant      target                 signature
#   EM-01       protocol-rules.rkt     EM-01  post_commit emit before the commit accepted
#   EM-07       protocol-rules.rkt     EM-07  post_commit at an inner commit accepted
#   EM-LP1-rkt  protocol-rules.rkt     EM-LP1 in-tx emit without legacy_phase accepted
#   EM-02       effect-sig.rkt         EM-02  failure value of the wrong type accepted
#   EM-03       effect-sig.rkt         EM-03  append/enqueue result read as an input word
#   EM-04       effect-sig.rkt         EM-04  project-scoped request with a cross-project word
#   EM-05       effect-sig.rkt         EM-05  suppress port's request under dry-run
#   EM-06       effect-sig.rkt         EM-06  missing sync accepted
#   EM-08       effect-sig.rkt         EM-08  missing delivery accepted
#   EM-09       effect-sig.rkt         EM-09  consume_decide as an input word accepted
#   EM-10       effect-sig.rkt         EM-10  execute with a post_commit-only phase accepted
set -u
SRC=$(pwd)
PER_TIMEOUT=900
MODS="compiler/effect-sig.rkt compiler/protocol-rules.rkt compiler/test-fixtures/effect-sig-test.rkt"
MUTANTS="EM-01:EM-01 EM-07:EM-07 EM-LP1-rkt:EM-LP1 EM-02:EM-02 EM-03:EM-03 EM-04:EM-04 EM-05:EM-05 EM-06:EM-06 EM-08:EM-08 EM-09:EM-09 EM-10:EM-10"

W=$(mktemp -d "${TMPDIR:-/tmp}/em-mutants.XXXXXX") || exit 2
trap 'rm -rf "$W"' EXIT
# Compiled files go under $W/zo (rosette is a read-only source collection in the store, so
# it cannot be compiled in place); racket's own collections are still read from `same`.
# Every run uses the same tree path $W/t, so the base's compiled files stay valid for it.
T="$W/t"; ZO="$W/zo"
export PLTCOMPILEDROOTS="$ZO:same"
mkdir "$W/src0"
cp -Rp compiler specs lang "$W/src0/" || { echo "em-mutants: copy failed" >&2; exit 2; }
chmod -R u+w "$W/src0"
fresh() { rm -rf "$T" "$ZO"; cp -Rp "$W/src0" "$T"; if [ -d "$W/zo0" ]; then cp -Rp "$W/zo0" "$ZO"; fi; }

echo "em-mutants: base"
fresh
if ! (cd "$T" && raco make $MODS && timeout $PER_TIMEOUT raco test $MODS) > "$W/base.log" 2>&1; then
  tail -40 "$W/base.log" >&2
  echo "em-mutants: FAIL the unmutated tests do not pass" >&2
  exit 1
fi
cp -Rp "$ZO" "$W/zo0"

# run ID SIG -> 0 killed, 1 not killed, 2 harness error
run() {
  id=$1; sig=$2; p="$SRC/checks/mutants/$id.patch"; log="$W/m-$id.log"
  test -f "$p" || { echo "  $id: missing $p" >&2; return 2; }
  n=$(grep -c '^+++ b/' "$p")
  [ "$n" -eq 1 ] || { echo "  $id: the patch must target exactly one file (has $n)" >&2; return 2; }
  fresh
  patch -p1 -F0 -N -s -d "$T" -i "$p" > "$log" 2>&1 || { cat "$log" >&2; echo "  $id: patch does not apply" >&2; return 2; }
  rc=0
  (cd "$T" && raco make $MODS && timeout $PER_TIMEOUT raco test $MODS) >> "$log" 2>&1 || rc=$?
  if [ $rc -ne 0 ] && grep -Fq "$sig" "$log"; then
    echo "  $id: KILLED (rc=$rc; a failing test names $sig)"; return 0
  fi
  echo "  $id: NOT KILLED (rc=$rc)"; tail -20 "$log"; return 1
}

fail=0
for m in $MUTANTS; do
  id=${m%%:*}; sig=${m#*:}
  run "$id" "$sig"; r=$?
  [ $r -eq 0 ] || { echo "em-mutants: $id NOT KILLED or harness error (r=$r)" >&2; fail=1; }
done
# The canary: a comment-only change, with a signature no test message contains.
run emnoop "EM-NOOP-NEVER"; r=$?
if [ $r -eq 1 ] && grep -q "tests passed" "$W/m-emnoop.log"; then
  echo "  emnoop: NOT KILLED (expected)"
else
  echo "em-mutants: the emnoop canary did not run clean (r=$r)" >&2; fail=1
fi
if [ $fail -ne 0 ]; then echo "FAIL em-mutants" >&2; exit 1; fi
echo "PASS em-mutants: 11 EM mutants KILLED, emnoop NOT KILLED"
