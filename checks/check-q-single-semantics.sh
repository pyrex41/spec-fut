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
#
# G2-22b′ (G2-DAG-PG row G2-22b′, control 7; Critic C8): one key function. q-coll's
# key_c is the meaning of text equality; its tables are read only by q-coll.rkt and
# its PostgreSQL face is generated only by compiler/coll-pg.rkt:
#   key-fn      an SQL function definition (CREATE [OR REPLACE] FUNCTION) in a .rkt
#               under compiler/ only in compiler/coll-pg.rkt (one named exception: q_lock, G2-40's
#               lock helper in q-render.rkt); and compiler/q-render.rkt
#               (the renderer) never spells a hand-made key: citext, lower( upper(
#               rtrim( ltrim( btrim( translate( unaccent (case-insensitive);
#   coll-table  q-coll's table readers (coll-key/table, coll-compare/table,
#               coll-table-for, load-coll-table, read-coll-table, a .tbl path) only in
#               compiler/q-coll.rkt, and its per-character weight coll-char-weight only
#               in q-coll.rkt and coll-pg.rkt.
# Fail closed (exit 2) if compiler/coll-pg.rkt has no function definition, q-coll.rkt
# no table reader, or q-render.rkt does not take its keys from coll-pg.rkt.
# Its must-fail mutant is checks/mutants/CP-2.patch (a hand-written key function in
# q-render.rkt), run by checks/check-q-mutants.sh (catcher gatek).
set -eu
root=${1:-.}
cd "$root"
interp=compiler/q-interp.rkt
for f in "$interp" compiler/q-core.rkt checks/q-oracle.rkt compiler/coll-pg.rkt compiler/q-coll.rkt compiler/q-render.rkt; do
  test -f "$f" || { echo "check-q-single-semantics: MISSING $f (fileset)" >&2; exit 2; }
done

files=$(find compiler checks -type f -name '*.rkt' | LC_ALL=C sort)
nocomment() { sed 's/;.*$//' "$1"; }

# Patterns (extended regular expressions).
p_banned='eval-q-concrete|eval-pred-concrete|eval-krel|eval-pred-sym'
p_entry='\(define \(q-interp '
p_pred="op-sym '(<|<=|>|>=|=|!=)\\)"
p_fn='CREATE (OR REPLACE )?FUNCTION'
p_handkey='citext|lower\(|upper\(|rtrim\(|ltrim\(|btrim\(|translate\(|unaccent'
p_table='coll-key/table|coll-compare/table|coll-table-for|load-coll-table|read-coll-table|\.tbl'
p_weight='coll-char-weight'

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

nocomment compiler/coll-pg.rkt | grep -Eq "$p_fn" ||
  { echo "check-q-single-semantics: HARNESS compiler/coll-pg.rkt defines no SQL function (rule key-fn would be vacuous)" >&2; exit 2; }
nocomment compiler/q-coll.rkt | grep -Eq "$p_table" ||
  { echo "check-q-single-semantics: HARNESS compiler/q-coll.rkt has no table reader (rule coll-table would be vacuous)" >&2; exit 2; }
grep -q '"coll-pg.rkt"' compiler/q-render.rkt ||
  { echo "check-q-single-semantics: HARNESS compiler/q-render.rkt does not take its keys from coll-pg.rkt" >&2; exit 2; }

fail=0
nentry=0
# G2-22b′ one key function (rules key-fn, coll-table), over the .rkt files under compiler/
for f in $(printf '%s\n' $files | grep '^compiler/'); do
  # The one named exception: G2-40's advisory-lock helper q_lock in the renderer, which is not a
  # key function (orchestrator ruling 2026-12-13). It is exempted by exact name, so any other SQL
  # function definition outside coll-pg.rkt, a key function included (CP-2), still fails.
  if [ "$f" != compiler/coll-pg.rkt ] && nocomment "$f" | { if [ "$f" = compiler/q-render.rkt ]; then grep -Ev 'CREATE (OR REPLACE )?FUNCTION q_lock\('; else cat; fi; } | grep -Eq "$p_fn"; then
    echo "check-q-single-semantics: FAIL key-fn $f (an SQL function definition outside compiler/coll-pg.rkt)"; fail=1
  fi
  if [ "$f" = compiler/q-render.rkt ] && nocomment "$f" | grep -Eiq "$p_handkey"; then
    echo "check-q-single-semantics: FAIL key-fn $f (a hand-made key: $(nocomment "$f" | grep -Eio "$p_handkey" | LC_ALL=C sort -u | tr '\n' ' '))"; fail=1
  fi
  if [ "$f" != compiler/q-coll.rkt ] && nocomment "$f" | grep -Eq "$p_table"; then
    echo "check-q-single-semantics: FAIL coll-table $f (reads q-coll's tables outside compiler/q-coll.rkt)"; fail=1
  fi
  case "$f" in compiler/q-coll.rkt|compiler/coll-pg.rkt) ;; *)
    if nocomment "$f" | grep -Eq "$p_weight"; then
      echo "check-q-single-semantics: FAIL coll-table $f (coll-char-weight outside q-coll.rkt and coll-pg.rkt)"; fail=1
    fi;;
  esac
done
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
  echo "FAIL check-q-single-semantics: a second Q-IR evaluator (QM-18) or key function (CP-2); $interp is the only Q-IR semantics, q-coll's key_c the only key"
  exit 1
fi
echo "PASS check-q-single-semantics: $interp is the only Q-IR evaluator, q-coll's key_c the only key function ($(printf '%s\n' "$files" | grep -c .) .rkt files under compiler/ and checks/)"
