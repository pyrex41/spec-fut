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
#   (G2-34: op-elab.rkt's tests join the catchers; G2-DAG row G2-34, G2-29 advisories)
#   QM-48       lang/op-elab.rkt       QM-48  a lock after the read view accepted without legacy-snapshot
#   EM-03op     lang/op-elab.rkt       EM-03  a let-port on an append port (its result feeds a guard) accepted
#   OE-SLOT1    lang/op-elab.rkt       OE-SLOT1  an emit token without its request slot (or the reverse) accepted
#   OE-DRY1     lang/op-elab.rkt       OE-DRY1   the dry-run commit -> rollback rewrite dropped
#   QM-19op     lang/op-elab.rkt       QM-19  an (on (sql-err s)) arm that branches on s accepted
#   (G2S-07: the phase-index twin, DSL-KERNEL K8)
#   OE-ERR1     lang/op-elab.rkt       OE-ERR1   a statement other than fail/abort/rollback-to at (err D) accepted
#   (G2S-07: the K-IR emit-token <-> request-slot link, RATIFY W5 ruling; killed through kir-verify)
#   SL-1        effect-sig.rkt         SL-1   a request slot some with no emit token (or a token with no slot) accepted
set -u
SRC=$(pwd)
PER_TIMEOUT=900
MODS="compiler/effect-sig.rkt compiler/protocol-rules.rkt compiler/test-fixtures/effect-sig-test.rkt compiler/lang/op-elab.rkt"
MUTANTS="EM-01:EM-01 EM-07:EM-07 EM-LP1-rkt:EM-LP1 EM-02:EM-02 EM-03:EM-03 EM-04:EM-04 EM-05:EM-05 EM-06:EM-06 EM-08:EM-08 EM-09:EM-09 EM-10:EM-10 QM-48:QM-48 EM-03op:EM-03 OE-SLOT1:OE-SLOT1 OE-DRY1:OE-DRY1 QM-19op:QM-19 OE-ERR1:OE-ERR1 SL-1:SL-1"

W=$(mktemp -d "${TMPDIR:-/tmp}/em-mutants.XXXXXX") || exit 2
trap 'chmod -R u+w "$W" 2>/dev/null; rm -rf "$W"' EXIT
trap 'exit 130' INT TERM
# Compiled files go under a per-run root (rosette is a read-only source collection in the store,
# so it cannot be compiled in place). The trailing ':' keeps the installation's default roots
# (same, and nix racket's lib/racket/compiled), so racket's own collections are never recompiled:
# with "$ZO:same" every run recompiled ~290 collection modules (93 s against 18 s).
# Each mutant runs in its own tree $W/t-ID with its own roots $W/zo-ID, seeded from the base's
# compiled files (rosette's stay valid at any tree path; the tree's own modules recompile).
JOBS=${EM_JOBS:-${NIX_BUILD_CORES:-4}}
[ "$JOBS" -gt 0 ] 2>/dev/null || JOBS=4
[ "$JOBS" -le 6 ] || JOBS=6
mkdir "$W/src0"
cp -Rp compiler specs lang "$W/src0/" || { echo "em-mutants: copy failed" >&2; exit 2; }
chmod -R u+w "$W/src0"
# fresh ID: a copy of the source (and of the base's compiled files) for one run
fresh() { T="$W/t-$1"; ZO="$W/zo-$1"; rm -rf "$T" "$ZO"; cp -Rp "$W/src0" "$T"; if [ -d "$W/zo0" ]; then cp -Rp "$W/zo0" "$ZO"; chmod -R u+w "$ZO"; fi; }

echo "em-mutants: base"
fresh base
if ! (cd "$T" && PLTCOMPILEDROOTS="$ZO:" raco make $MODS && PLTCOMPILEDROOTS="$ZO:" timeout $PER_TIMEOUT raco test $MODS) > "$W/base.log" 2>&1; then
  tail -40 "$W/base.log" >&2
  echo "em-mutants: FAIL the unmutated tests do not pass" >&2
  exit 1
fi
cp -Rp "$ZO" "$W/zo0"

# run ID SIG -> 0 killed, 1 not killed, 2 harness error; its report goes to $W/r-ID
run() {
  id=$1; sig=$2; p="$SRC/checks/mutants/$id.patch"; log="$W/m-$id.log"
  test -f "$p" || { echo "  $id: missing $p" >&2; return 2; }
  n=$(grep -c '^+++ b/' "$p")
  [ "$n" -eq 1 ] || { echo "  $id: the patch must target exactly one file (has $n)" >&2; return 2; }
  fresh "$id"
  patch -p1 -F0 -N -s -d "$T" -i "$p" > "$log" 2>&1 || { cat "$log" >&2; echo "  $id: patch does not apply" >&2; return 2; }
  rc=0
  (cd "$T" && PLTCOMPILEDROOTS="$ZO:" raco make $MODS && PLTCOMPILEDROOTS="$ZO:" timeout $PER_TIMEOUT raco test $MODS) >> "$log" 2>&1 || rc=$?
  chmod -R u+w "$T" "$ZO" 2>/dev/null; rm -rf "$T" "$ZO"
  # killed only by a test FAILURE whose message names the id (the `ID:` prefix every must-fail
  # message uses), so an unrelated breakage, or a diagnostic quoting the id, does not count
  if [ $rc -ne 0 ] && grep -Fq "$sig:" "$log"; then
    echo "  $id: KILLED (rc=$rc; a failing test names $sig)"; return 0
  fi
  echo "  $id: NOT KILLED (rc=$rc)"; tail -20 "$log"; return 1
}
# job ID SIG: run in the background, report and status to files
job() { run "$1" "$2" > "$W/r-$1" 2>&1; echo $? > "$W/s-$1"; }

ALL="$MUTANTS emnoop:EM-NOOP-NEVER"
i=0
for m in $ALL; do
  job "${m%%:*}" "${m#*:}" &
  i=$((i+1))
  [ $((i % JOBS)) -ne 0 ] || wait
done
wait
fail=0
for m in $MUTANTS; do
  id=${m%%:*}
  cat "$W/r-$id"; r=$(cat "$W/s-$id" 2>/dev/null || echo 2)
  [ "$r" -eq 0 ] || { echo "em-mutants: $id NOT KILLED or harness error (r=$r)" >&2; fail=1; }
done
# The canary: a comment-only change, with a signature no test message contains.
r=$(cat "$W/s-emnoop" 2>/dev/null || echo 2)
if [ "$r" -eq 1 ] && grep -q "tests passed" "$W/m-emnoop.log"; then
  echo "  emnoop: NOT KILLED (expected)"
else
  cat "$W/r-emnoop"; echo "em-mutants: the emnoop canary did not run clean (r=$r)" >&2; fail=1
fi
if [ $fail -ne 0 ]; then echo "FAIL em-mutants" >&2; exit 1; fi
echo "PASS em-mutants: 11 EM mutants, SL-1 and 6 op-elab mutants (QM-48, EM-03op, OE-SLOT1, OE-DRY1, QM-19op, OE-ERR1) KILLED, emnoop NOT KILLED"
