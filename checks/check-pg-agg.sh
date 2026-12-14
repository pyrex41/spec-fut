#!/bin/sh
# Aggregates on PostgreSQL (G2-25′; G2-DAG-PG row G2-25′): the aggregate legs of the `postgres` check.
#
#   sh checks/check-pg-agg.sh Q-PG-RUNNER Q-SQLITE-RUNNER WORK-DIR
#
# Called by checks/check-postgres.sh from the source root, with PGHOST/PGPORT and the S0-pg session
# (PGOPTIONS) exported.
#   policy  q-compiler on checks/qagg: every query passes q-rules (fd-group, enum-agg-order, tenant
#           non-interference by Z3 over Q-sym) and renders through q-render.rkt.
#   bag     checks/qagg/{schema,queries,corpus}.json: Q-conc == PostgreSQL == SQLite as bags on
#           count, count-col, sum, min and max; keyed and whole-table groups (one row over no rows:
#           MAX NULL, INV-01's shape); a nullable text key (NULL is one group); dependent columns
#           through a join and a left join (count-col 0 on the NULL-extended side); HAVING as a
#           filter over the group; a sum past 2^31.
#   42803   the plan-dependence demonstration: corpus.json hand_pg, hand-rendered SQL run on the
#           corpus database. Each loose GROUP BY (a column neither grouped, aggregated nor dependent
#           on a grouped primary key) is refused by PostgreSQL with SQLSTATE 42803, and its Q-IR
#           twin (must_reject, same name) is rejected by q-rules fd-group (the q-rules unit QM-24
#           reads the same entries); the PK twin is accepted.
# Exit 0 when every leg is green; 1 otherwise. (QM-24 and QM-36 are q-rules units, run by q-mutants.)
set -eu
QPG=$1
QSQ=$2
D=$3
mkdir -p "$D"
export PLTCOMPILEDROOTS="$D/zo:"
raco make compiler/q-compiler.rkt checks/q-oracle.rkt
A=checks/qagg
fail() { echo "FAIL postgres (aggregates): $*" >&2; exit 1; }
t0=$(date +%s)

racket compiler/q-compiler.rkt $A/schema.json $A/queries.json "$D/out" > "$D/policy.log" 2>&1 ||
  { cat "$D/policy.log"; fail "q-compiler (q-rules fd-group, enum-agg-order, non-interference) rejects checks/qagg"; }
echo "PASS aggregate policy: every query of checks/qagg passes q-rules"

psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE qagg;"
psql -X -q -v ON_ERROR_STOP=1 -d qagg -f "$D/out/schema_pg.sql" > /dev/null
racket checks/q-oracle.rkt --corpus $A/corpus.json --seed-sql $A/schema.json > "$D/seed.sql"
psql -X -q -v ON_ERROR_STOP=1 -d qagg -f "$D/seed.sql" > /dev/null
racket checks/q-oracle.rkt --corpus $A/corpus.json --plan > "$D/plan.tsv"
racket checks/q-oracle.rkt --corpus $A/corpus.json --expected $A/schema.json $A/queries.json > "$D/oracle.out"
"$QPG" "host=$PGHOST port=$PGPORT dbname=qagg" "$D/out/queries_pg.sql" "$D/plan.tsv" > "$D/pg.out"
cmp "$D/oracle.out" "$D/pg.out" || { diff "$D/oracle.out" "$D/pg.out" | head -20; fail "bag leg: Q-conc != PostgreSQL"; }
[ -f "$D/out/schema_sqlite.sql" ] || fail "bag leg: no SQLite rendering"
sqlite3 "$D/qagg.sqlite" < "$D/out/schema_sqlite.sql"
sqlite3 "$D/qagg.sqlite" < "$D/seed.sql"
"$QSQ" "$D/qagg.sqlite" "$D/out/queries_sqlite.sql" "$D/plan.tsv" > "$D/sqlite.out"
cmp "$D/oracle.out" "$D/sqlite.out" || { diff "$D/oracle.out" "$D/sqlite.out" | head -20; fail "bag leg: Q-conc != SQLite"; }
# vacuity: a whole-table group over no rows is one row (count 0, the rest NULL), and a NULL max
grep -A1 -x 'CASE whole tenant_id=30,p=1' "$D/oracle.out" | grep -qx '0|0|\\N|\\N|\\N' ||
  fail "bag leg: no whole-table group over no rows (vacuous)"
grep -A1 -x 'CASE max_seq tenant_id=10,p=2' "$D/oracle.out" | grep -qx '\\N' || fail "bag leg: no all-NULL MAX (vacuous)"
grep -q '^4294967299$\|[|]4294967299[|]' "$D/oracle.out" || fail "bag leg: no sum past 2^31 (vacuous)"
echo "PASS aggregate bag leg: Q-conc == PostgreSQL == SQLite on $(grep -c '^CASE ' "$D/oracle.out") cases ($(grep -vc '^CASE \|^END' "$D/oracle.out") rows)"

# 42803 leg: name<TAB>sqlstate<TAB>sql per hand_pg entry; each 42803 name is a must_reject name
racket -e '(require json) (define c (call-with-input-file (vector-ref (current-command-line-arguments) 0) read-json))
  (define mr (for/list ([m (hash-ref c (quote must_reject))]) (hash-ref m (quote name))))
  (for ([h (hash-ref c (quote hand_pg))])
    (unless (or (equal? (hash-ref h (quote sqlstate)) "00000") (member (hash-ref h (quote name)) mr))
      (error "hand_pg entry without a must_reject twin" (hash-ref h (quote name))))
    (printf "~a\t~a\t~a\n" (hash-ref h (quote name)) (hash-ref h (quote sqlstate)) (hash-ref h (quote sql))))' \
  $A/corpus.json > "$D/hand.tsv"
n42=0
while IFS="$(printf '\t')" read -r name want sql; do
  got=00000
  if ! psql -X -q -v ON_ERROR_STOP=1 -v VERBOSITY=verbose -d qagg -c "$sql" > "$D/hand-$name.out" 2>&1; then
    got=$(sed -n 's/^ERROR:  \([0-9A-Z]\{5\}\): .*/\1/p' "$D/hand-$name.out" | head -1)
  fi
  echo "hand $name: SQLSTATE $got (want $want)"
  [ "$got" = "$want" ] || { cat "$D/hand-$name.out"; fail "hand-rendered $name gave $got, not $want"; }
  [ "$want" = 42803 ] && n42=$((n42 + 1))
done < "$D/hand.tsv"
[ $n42 -ge 1 ] || fail "42803 leg: no loose GROUP BY refused (vacuous)"
echo "PASS aggregate 42803 leg: $n42 hand-rendered loose GROUP BYs refused by PostgreSQL with 42803 (their Q-IR twins: fd-group), the PK twin accepted"
echo "PASS aggregates (G2-25′): policy, bag and 42803 legs green ($(( $(date +%s) - t0 )) s)"
