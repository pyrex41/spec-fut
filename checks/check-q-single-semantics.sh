#!/bin/sh
# One Q-IR semantics (G2-05; G2-DESIGN §3.2 and §6, Critic C8 and C13; QM-18).
#
#   sh checks/check-q-single-semantics.sh [ROOT]     (ROOT defaults to .)
#
# compiler/q-interp.rkt is the only Q-IR evaluator: q-core.rkt's proofs run it
# under Q-sym and checks/q-oracle.rkt runs it under Q-conc (compiler/q-dom.rkt).
# This grep gate fails (exit 1) when a second evaluator reappears in any .rkt
# file under compiler/ or checks/. The `query` check runs it first.
#
# Rules (comments, i.e. text after `;`, are ignored by every rule):
#   banned-name    the names of the evaluators G2-05 removed (eval-q-concrete,
#                  eval-pred-concrete, eval-krel, eval-pred-sym) appear nowhere;
#   entry          `(define (q-interp ` is defined exactly once, in
#                  compiler/q-interp.rkt;
#   pred-dispatch  a match arm on one comparison operator, `(app op-sym '<)`
#                  and likewise for <= > >= = != (a predicate evaluator), only in
#                  compiler/q-interp.rkt (q-core.rkt's typing matches
#                  `(or '< ...)` and its renderer `(app op-sym op)`, neither of
#                  which is this pattern);
#   db-scan        a `scan` arm, `(app op-sym 'scan)`, whose own or next line
#                  reads a table's rows with `hash-ref` (an evaluator's scan; the
#                  typing and the renderer read the schema), only in
#                  compiler/q-interp.rkt.
# Fail closed (exit 2): compiler/q-interp.rkt, compiler/q-core.rkt and
# checks/q-oracle.rkt must be present (the old concrete evaluator lived in
# q-core.rkt and was called from q-oracle.rkt, so the check's fileset must hold
# both), and each of the entry, pred-dispatch and db-scan patterns must match in
# compiler/q-interp.rkt itself, so a reformatted interpreter cannot make a rule
# vacuous.
#
# Its must-fail mutant is checks/mutants/QM-18.patch (eval-pred-concrete and
# eval-q-concrete re-added verbatim to q-core.rkt), run by checks/check-q-mutants.sh.
# Extending the gate to key/compare functions (key_c, le_c) is G2-22b/G2-33.
set -eu
root=${1:-.}
cd "$root"
interp=compiler/q-interp.rkt
for f in "$interp" compiler/q-core.rkt checks/q-oracle.rkt; do
  test -f "$f" || { echo "check-q-single-semantics: MISSING $f (fileset)" >&2; exit 2; }
done

files=$(find compiler checks -type f -name '*.rkt' | LC_ALL=C sort)
nocomment() { sed 's/;.*$//' "$1"; }

# Patterns (extended regular expressions).
p_banned='eval-q-concrete|eval-pred-concrete|eval-krel|eval-pred-sym'
p_entry='\(define \(q-interp '
p_pred="op-sym '(<|<=|>|>=|=|!=)\\)"

# db-scan: line numbers of `scan` arms whose own or next line has hash-ref.
db_scan_lines() {
  nocomment "$1" | awk -v arm="op-sym 'scan)" '
    { line[NR] = $0 }
    END { for (i = 1; i <= NR; i++)
            if (index(line[i], arm) && (index(line[i], "hash-ref") || index(line[i + 1], "hash-ref"))) print i }'
}

# Self-test: every structural pattern matches in the interpreter itself.
nocomment "$interp" | grep -Eq "$p_entry" ||
  { echo "check-q-single-semantics: HARNESS $interp has no '(define (q-interp ' (rule entry would be vacuous)" >&2; exit 2; }
nocomment "$interp" | grep -Eq "$p_pred" ||
  { echo "check-q-single-semantics: HARNESS $interp has no comparison arm (rule pred-dispatch would be vacuous)" >&2; exit 2; }
test -n "$(db_scan_lines "$interp")" ||
  { echo "check-q-single-semantics: HARNESS $interp has no db-reading scan arm (rule db-scan would be vacuous)" >&2; exit 2; }

fail=0
nentry=0
for f in $files; do
  n=$(nocomment "$f" | grep -Ec "$p_banned" || true)
  if [ "$n" -gt 0 ]; then
    echo "check-q-single-semantics: FAIL banned-name $f ($n line(s): $(nocomment "$f" | grep -Eo "$p_banned" | LC_ALL=C sort -u | tr '\n' ' '))"
    fail=1
  fi
  e=$(nocomment "$f" | grep -Ec "$p_entry" || true)
  nentry=$((nentry + e))
  if [ "$e" -gt 0 ] && [ "$f" != "$interp" ]; then
    echo "check-q-single-semantics: FAIL entry $f defines q-interp"; fail=1
  fi
  [ "$f" = "$interp" ] && continue
  n=$(nocomment "$f" | grep -Ec "$p_pred" || true)
  if [ "$n" -gt 0 ]; then
    echo "check-q-single-semantics: FAIL pred-dispatch $f ($n comparison arm(s) outside $interp)"; fail=1
  fi
  l=$(db_scan_lines "$f" | tr '\n' ' ')
  if [ -n "$l" ]; then
    echo "check-q-single-semantics: FAIL db-scan $f (line(s) ${l% }: a scan arm reads rows outside $interp)"; fail=1
  fi
done
if [ "$nentry" -ne 1 ]; then
  echo "check-q-single-semantics: FAIL entry q-interp defined $nentry times (want 1, in $interp)"; fail=1
fi
if [ "$fail" -ne 0 ]; then
  echo "FAIL check-q-single-semantics: a second Q-IR evaluator (QM-18); $interp is the only Q-IR semantics"
  exit 1
fi
echo "PASS check-q-single-semantics: $interp is the only Q-IR evaluator ($(printf '%s\n' "$files" | grep -c .) .rkt files under compiler/ and checks/)"
