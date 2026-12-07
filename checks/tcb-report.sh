#!/bin/sh
# K-IR trusted-computing-base report (G1-15; G1-DESIGN §12 and Critic S6).
#
#   sh checks/tcb-report.sh [ROOT]        (ROOT defaults to .)
#
# 1. Classification gate. Every .rkt file under ROOT/compiler (test-fixtures/
#    included) must appear in exactly one class of the table below: trusted,
#    support (trusted, but outside the 178-line baseline on both sides),
#    untrusted, or out (out of G1 scope: Q-IR, T-IR, layout, test fixtures).
#    An unclassified module, a table row naming a file that does not exist, or a
#    file listed twice fails the run (exit 1). The checks/ harness modules in
#    the untrusted class are named too, and must exist.
# 2. Report. Per module: raw `wc -l`, and the lines outside top-level
#    `(module+ test` forms (a top-level form starts with "(" in column 0), with
#    the non-blank, non-comment part of those. Then the like-for-like compare
#    against the 178-line baseline.
#
# Baseline, measured at 4fa3461 (G1-DESIGN §12; derivation recorded in the
# G1-15 evidence):
#   core.rkt:13-60      eval-core          48
#   core.rkt:62-81      render-core        20
#   compiler.rkt:13-70  checked-ledger     58
#   compiler.rkt:72-103 compile-ledger     32
#   sequent.rkt:5-24    discharge/expect   20   (term, hi, lo, diagnostic-vars,
#                                                discharge, expect)
#   total                                 178
# The after side counts the same sequent.rkt region (from `(struct term` to the
# end of `(define (expect`), measured, plus the non-test lines of every trusted
# module: the successors of eval-core/render-core/checked-ledger/compile-ledger.
# It counts whole module bodies (requires, comments, CLI) where the baseline
# counted function ranges, so it overcounts the after side, never under.
# The support class was trusted at 4fa3461 too and is outside the 178 on both
# sides; its whole-file baseline sizes at 4fa3461 are listed for comparison.
#
# compiler/lower-erl.rkt's own header calls it untrusted (its output is checked
# by erlc -Werror and the oracle replay); G1-DESIGN §12 lists it as trusted, and
# it is counted trusted here, which can only overstate the TCB.
#
# A trusted like-for-like total above 800 lines prints a FLAG line (G1-DESIGN
# §12: reviewers push back above about 800). It is a report, not a failure.
set -eu
root=${1:-.}
cd "$root"
test -d compiler || { echo "tcb-report: no compiler/ under $root" >&2; exit 2; }

baseline=178
budget=800

# class  file  [baseline whole-file lines at 4fa3461, support class only]
table='
trusted compiler/prims.rkt
trusted compiler/kir-sig.rkt
trusted compiler/kir-interp.rkt
trusted compiler/kir-dom.rkt
trusted compiler/kir-verify.rkt
trusted compiler/residual.rkt
trusted compiler/kir-tv.rkt
trusted compiler/lower.rkt
trusted compiler/lower-c.rkt
trusted compiler/lower-erl.rkt
trusted compiler/abi.rkt
trusted compiler/core.rkt
trusted compiler/compiler.rkt
support compiler/sequent.rkt 59
support compiler/ledger-rules.rkt 40
support compiler/protocol-rules.rkt 41
support compiler/diagnostics.rkt 36
support compiler/vc-scope.rkt 6
untrusted compiler/kir-pe.rkt
untrusted compiler/cegis.rkt
untrusted compiler/spec-compat.rkt
untrusted checks/check-kir-lint.rkt
untrusted checks/check-emitter-purity.rkt
untrusted checks/mutant-build.rkt
out compiler/q-core.rkt
out compiler/q-rules.rkt
out compiler/q-datalog.rkt
out compiler/q-compiler.rkt
out compiler/q-schema.rkt
out compiler/store-schema.rkt
out compiler/rollout-compiler.rkt
out compiler/layout.rkt
out compiler/test-fixtures/legacy-signature.rkt
out compiler/test-fixtures/kir-verify-test.rkt
out compiler/test-fixtures/pe-differential.rkt
out compiler/test-fixtures/tv-test.rkt
out compiler/test-fixtures/erl-lower-test.rkt
out compiler/test-fixtures/pe-c-test.rkt
'

rows=$(printf '%s\n' "$table" | awk 'NF')
fail=0

# Table rows must name existing files, each once.
dups=$(printf '%s\n' "$rows" | awk '{print $2}' | LC_ALL=C sort | uniq -d)
for f in $dups; do echo "DUPLICATE classification: $f" >&2; fail=1; done
for f in $(printf '%s\n' "$rows" | awk '{print $2}'); do
  test -f "$f" || { echo "MISSING classified module: $f" >&2; fail=1; }
done
# Every compiler module must be classified.
for f in $(find compiler -type f -name '*.rkt' | LC_ALL=C sort); do
  printf '%s\n' "$rows" | awk -v f="$f" '$2 == f {found=1} END {exit !found}' ||
    { echo "UNCLASSIFIED module: $f (classify it in checks/tcb-report.sh)" >&2; fail=1; }
done
test "$fail" -eq 0 || { echo "FAIL tcb-report: classification incomplete" >&2; exit 1; }

# Lines outside top-level (module+ test ...) forms: "total code".
nontest() {
  awk '
    /^\(/ { intest = ($0 ~ /^\(module\+ test([ \t]|$)/) }
    !intest { n++; if ($0 !~ /^[ \t]*$/ && $0 !~ /^[ \t]*;/) c++ }
    END { printf "%d %d\n", n, c }' "$1"
}

# The sequent.rkt discharge/expect region, measured the same way as the baseline.
seq_region=$(awk '
  /^\(struct term / { on = 1 }
  on && /^\(define \(expect / { inexpect = 1 }
  on && inexpect && /^[ \t]*$/ { exit }
  on { n++ }
  END { print n + 0 }' compiler/sequent.rkt)
test "$seq_region" -gt 0 ||
  { echo "tcb-report: discharge/expect region not found in compiler/sequent.rkt" >&2; exit 2; }

echo "K-IR TCB report (G1-15). Baseline ${baseline} lines at 4fa3461."
echo
for class in trusted support untrusted out; do
  echo "== $class"
  printf '%-44s %6s %8s %6s\n' module wc-l non-test code
  printf '%s\n' "$rows" | awk -v c="$class" '$1 == c {print $2}' |
    while read -r f; do
      raw=$(wc -l < "$f" | tr -d ' ')
      set -- $(nontest "$f")
      printf '%-44s %6s %8s %6s\n' "$f" "$raw" "$1" "$2"
    done
  printf '%s\n' "$rows" | awk -v c="$class" '$1 == c {print $2}' | {
    traw=0; tnt=0; tc=0
    while read -r f; do
      raw=$(wc -l < "$f" | tr -d ' ')
      set -- $(nontest "$f")
      traw=$((traw + raw)); tnt=$((tnt + $1)); tc=$((tc + $2))
    done
    printf '%-44s %6s %8s %6s\n' "total $class" "$traw" "$tnt" "$tc"
  }
  echo
done

trusted_nt=0; trusted_code=0
for f in $(printf '%s\n' "$rows" | awk '$1 == "trusted" {print $2}'); do
  set -- $(nontest "$f")
  trusted_nt=$((trusted_nt + $1)); trusted_code=$((trusted_code + $2))
done
after=$((trusted_nt + seq_region))
support_base=$(printf '%s\n' "$rows" | awk '$1 == "support" {s += $3} END {print s + 0}')
support_now=0
for f in $(printf '%s\n' "$rows" | awk '$1 == "support" {print $2}'); do
  support_now=$((support_now + $(wc -l < "$f" | tr -d ' ')))
done

echo "== like-for-like compare (sequent.rkt discharge/expect counted on both sides)"
echo "baseline (4fa3461 function ranges incl. sequent 5-24)      ${baseline}"
echo "sequent.rkt discharge/expect region now                     ${seq_region}"
echo "trusted modules, non-test lines                            ${trusted_nt}"
echo "after = trusted non-test + sequent region                  ${after}"
echo "after, non-blank non-comment trusted + sequent region      $((trusted_code + seq_region))"
echo "ratio after/baseline (x100)                                $((after * 100 / baseline))"
echo "excluding sequent on both sides: $((baseline - seq_region)) -> ${trusted_nt}"
echo "support class whole-file lines: ${support_base} at 4fa3461 -> ${support_now} now (outside the ${baseline} on both sides)"
if [ "$after" -gt "$budget" ]; then
  echo "FLAG: like-for-like trusted lines ${after} > ${budget} (G1-DESIGN §12 review threshold; Reuben §7.4 accepted ~640-660)"
fi
echo "PASS tcb-report: every compiler module is classified"
