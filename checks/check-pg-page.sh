#!/bin/sh
# ORDER BY, keyset and LIMIT on PostgreSQL (G2-24′; G2-DAG-PG row G2-24′): the pagination legs of the
# `postgres` check.
#
#   sh checks/check-pg-page.sh Q-PG-RUNNER Q-SQLITE-RUNNER WORK-DIR
#
# Called by checks/check-postgres.sh from the source root, with PGHOST/PGPORT, the S0-pg session
# (PGOPTIONS) and S0_PG_CHECK exported. Every list below is compared as a LIST (Q_ORDERED: the
# runners keep the engine's row order; q-oracle --ordered keeps q-interp's).
#   policy  q-compiler on both corpora: every query passes q-rules, including order-total and, per
#           keyset, the keyset lemma (Z3, Q-sym): the printed successor predicate == q-interp's
#           keyset meaning.
#   page    checks/qpage/{schema,queries,corpus}.json, 2002 rows (DIALECT §11: 42 NULL keys, ties):
#           Q-conc == PostgreSQL == SQLite on first pages, page walks forward and backward (cursor =
#           the last row of the previous page) under four orders, FG's four NULL-cursor cases at
#           the NULL boundary and inside the tail, ORDER BY + LIMIT with NULLS FIRST / LAST, plain
#           text in code point order.
#   pg      checks/qpage/pg-{schema,queries,corpus}.json, PG only: enum ORDER BY in declaration order
#           (corpus 7b), a utf8mb3_general_ci no_ctl key ordered and paged by its key, ties by id.
#   explain checks/qpage/explain.json on the page database (its indexes, ANALYZE,
#           enable_seqscan=off, no parallel workers): EXPLAIN (COSTS OFF) of each keyset with its
#           bound parameters, normalized (literals -> ?), == checks/golden/explain-pg.txt (pinned,
#           never written by a check), which shows an Index Cond on the row comparison.
#   mutants (each in a scratch copy, patch -F0, exactly its one target file; SQL rendered by
#           checks/qpage.rkt, so a lowering the lemma would reject still reaches the database):
#     QM-07     q-render drops NULLS FIRST/LAST -> page leg red (created_asc: PG puts NULLs last);
#     QM-20a-d  q-render keyset-pred, one per FG case (forward/backward x non-NULL/NULL cursor) -> the
#               page leg red on that case's page, and the keyset lemma rejects page_fwd/page_bwd;
#     QM-35     q-dom orders an enum by its label -> pg leg red (by_prio);
#     QM-08p    q-render prints the row comparison as the expanded OR chain (QM-08′) -> explain red.
# Exit 0 when every leg is green and every mutant is killed with its signature; 1 otherwise.
set -eu
QPG=$1
QSQ=$2
D=$3
SRC=$(pwd)
mkdir -p "$D"
export PLTCOMPILEDROOTS="$D/zo:"
raco make checks/qpage.rkt compiler/q-compiler.rkt checks/q-oracle.rkt
P=checks/qpage
fail() { echo "FAIL postgres (pagination): $*" >&2; exit 1; }

# list_leg ROOT DB OUT SCHEMA QUERIES CORPUS -> 0 equal, 1 a MISMATCH printed, 2 harness
list_leg() {
  root=$1 db=$2 o=$3 sch=$SRC/$4 qs=$SRC/$5 cor=$SRC/$6 rc=0
  mkdir -p "$o"
  (cd "$root" && racket checks/qpage.rkt render "$sch" "$qs" "$o") || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE $db;" || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$o/schema_pg.sql" > /dev/null || return 2
  (cd "$root" && racket checks/q-oracle.rkt --corpus "$cor" --seed-sql "$sch") > "$o/seed.sql" || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$o/seed.sql" > /dev/null || return 2
  (cd "$root" && racket checks/q-oracle.rkt --corpus "$cor" --plan) > "$o/plan.tsv" || return 2
  if [ -n "${EXPECTED:-}" ]; then cp "$EXPECTED" "$o/oracle.out"   # a q-render mutant: q-interp is the base's
  else (cd "$root" && racket checks/q-oracle.rkt --corpus "$cor" --ordered "$sch" "$qs") > "$o/oracle.out" || return 2; fi
  Q_ORDERED=1 "$QPG" "host=$PGHOST port=$PGPORT dbname=$db" "$o/queries_pg.sql" "$o/plan.tsv" > "$o/pg.out" || return 2
  cmp_list pg "$o/oracle.out" "$o/pg.out" || rc=1
  if [ -f "$o/schema_sqlite.sql" ]; then
    rm -f "$o/db.sqlite"
    sqlite3 "$o/db.sqlite" < "$o/schema_sqlite.sql" || return 2
    sqlite3 "$o/db.sqlite" < "$o/seed.sql" || return 2
    Q_ORDERED=1 "$QSQ" "$o/db.sqlite" "$o/queries_sqlite.sql" "$o/plan.tsv" > "$o/sqlite.out" || return 2
    cmp_list sqlite "$o/oracle.out" "$o/sqlite.out" || rc=1
  fi
  return $rc
}
# cmp_list ENGINE EXPECTED GOT: equal, or one MISMATCH line per differing case (first differing row)
cmp_list() {
  cmp -s "$2" "$3" && return 0
  awk -v eng="$1" '
    FNR == 1 { f++ }
    /^CASE / { c = $0; n = 0; next }
    { n++; k = c SUBSEP n; if (f == 1) e[k] = $0; else g[k] = $0; cs[c] = 1; if (n > m[c]) m[c] = n }
    END { for (c in cs) for (i = 1; i <= m[c]; i++) { k = c SUBSEP i
            if (e[k] != g[k]) { print "MISMATCH " eng " " substr(c, 6) " row " i ": expected " e[k] " got " g[k]; break } } }
  ' "$2" "$3" | LC_ALL=C sort
  return 1
}
# explain_leg ROOT DB OUT -> writes OUT/explain.txt (normalized plans), 0 or 2
explain_leg() {
  root=$1 db=$2 o=$3
  (cd "$root" && racket checks/qpage.rkt render "$SRC/$P/schema.json" "$SRC/$P/queries.json" "$o") || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE $db;" || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$o/schema_pg.sql" > /dev/null || return 2
  (cd "$root" && racket checks/q-oracle.rkt --corpus "$SRC/$P/corpus.json" --seed-sql "$SRC/$P/schema.json") |
    psql -X -q -v ON_ERROR_STOP=1 -d "$db" > /dev/null || return 2
  racket -e '(require json) (for ([s (hash-ref (call-with-input-file (vector-ref (current-command-line-arguments) 0) read-json) (quote setup))]) (printf "~a;\n" s))' \
    "$SRC/$P/explain.json" | psql -X -q -v ON_ERROR_STOP=1 -d "$db" > /dev/null || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -c "ANALYZE;" || return 2
  (cd "$root" && racket checks/q-oracle.rkt --corpus "$SRC/$P/explain.json" --plan) > "$o/explain.tsv" || return 2
  PGOPTIONS="$PGOPTIONS -c enable_seqscan=off -c max_parallel_workers_per_gather=0 -c jit=off" Q_EXPLAIN=1 \
    "$QPG" "host=$PGHOST port=$PGPORT dbname=$db" "$o/queries_pg.sql" "$o/explain.tsv" > "$o/explain.raw" || return 2
  sed -E -e "/^CASE /!s/'[^']*'::[a-z ]+/?/g" -e '/^CASE /!s/\$[0-9]+/?/g' -e '/^CASE /!s/([^A-Za-z0-9_])-?[0-9]+/\1?/g' \
    "$o/explain.raw" > "$o/explain.txt"
}

GOLD=checks/golden/explain-pg.txt
t0=$(date +%s)
[ -f "$GOLD" ] || fail "the pin $GOLD is missing"
grep -q '^ *Index Cond: (ROW(' "$GOLD" || fail "the pin shows no Index Cond on a keyset row comparison"
racket compiler/q-compiler.rkt $P/schema.json $P/queries.json "$D/policy" > "$D/policy.log" 2>&1 ||
  { cat "$D/policy.log"; fail "q-compiler (q-rules order-total, keyset lemma) rejects checks/qpage"; }
racket compiler/q-compiler.rkt $P/pg-schema.json $P/pg-queries.json "$D/policy-pg" > "$D/policy-pg.log" 2>&1 ||
  { cat "$D/policy-pg.log"; fail "q-compiler rejects checks/qpage/pg-*"; }
echo "PASS pagination policy: every query of both corpora passes q-rules (order-total; the keyset lemma proved per keyset)"
rc=0; list_leg "$SRC" page "$D/page" $P/schema.json $P/queries.json $P/corpus.json > "$D/page.log" 2>&1 || rc=$?
cat "$D/page.log"; [ $rc -eq 0 ] || fail "page leg (rc=$rc)"
[ -f "$D/page/sqlite.out" ] || fail "the page leg ran no SQLite comparison"
grep -q '\\N' "$D/page/oracle.out" || fail "page leg: no NULL key in any expected page (vacuous)"
echo "PASS page leg: Q-conc == PostgreSQL == SQLite as lists on $(grep -c '^CASE ' "$D/page/oracle.out") cases ($(grep -vc '^CASE \|^END' "$D/page/oracle.out") rows) over 2002 rows"
rc=0; list_leg "$SRC" pgonly "$D/pg" $P/pg-schema.json $P/pg-queries.json $P/pg-corpus.json > "$D/pg.log" 2>&1 || rc=$?
cat "$D/pg.log"; [ $rc -eq 0 ] || fail "pg leg (rc=$rc)"
echo "PASS pg leg: Q-conc == PostgreSQL as lists on $(grep -c '^CASE ' "$D/pg/oracle.out") cases (enum declaration order, no_ctl collated key)"
rc=0; explain_leg "$SRC" xpl "$D/x" > "$D/x.log" 2>&1 || rc=$?
[ $rc -eq 0 ] || { cat "$D/x.log"; fail "explain leg (rc=$rc)"; }
cmp -s "$GOLD" "$D/x/explain.txt" || { diff "$GOLD" "$D/x/explain.txt" | head -40; fail "EXPLAIN differs from $GOLD"; }
echo "PASS explain-pg: $(grep -c '^CASE ' "$GOLD") keyset plans == $GOLD ($(grep -c 'Index Cond: (ROW(' "$GOLD") Index Cond lines on a row comparison)"

# mutant ID LEG: a scratch copy with checks/mutants/ID.patch; LEG page | pg | explain | lemma
mutant() {
  id=$1 leg=$2 M="$D/m-$1"
  if [ "$leg" = lemma ]; then
    (cd "$M" && racket compiler/q-compiler.rkt $P/schema.json $P/queries.json "$M/lemma") 2>&1 |
      grep -o 'successor predicate differs from the keyset meaning' | head -1
    return 0
  fi
  rm -rf "$M"; mkdir -p "$M"
  cp -R compiler checks specs "$M/"
  chmod -R u+w "$M"
  target=$(sed -n 's|^+++ b/||p' "$SRC/checks/mutants/$id.patch")
  (cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$id.patch") || { echo "PATCH-FAIL $id"; return 2; }
  [ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks"; diff -rq "$SRC/specs" "$M/specs")" = \
    "Files $SRC/$target and $M/$target differ" ] || { echo "PATCH-SCOPE $id"; return 2; }
  db=$(printf '%s' "$id" | tr -d '-' | tr 'A-Z' 'a-z')
  case $leg in
    page) EXPECTED=$D/page/oracle.out list_leg "$M" "p_$db" "$M/out" $P/schema.json $P/queries.json $P/corpus.json ;;
    pg) list_leg "$M" "g_$db" "$M/out" $P/pg-schema.json $P/pg-queries.json $P/pg-corpus.json ;;
    explain) explain_leg "$M" "x_$db" "$M/out" || return 2
             if cmp -s "$GOLD" "$M/out/explain.txt"; then return 0; fi
             diff "$GOLD" "$M/out/explain.txt" | sed -n -e 's/^< /MISMATCH explain expected: /p' -e 's/^> /MISMATCH explain got: /p'; return 1 ;;
  esac
}
# run_mutant ID LEG SIGNATURE [LEMMA]: killed when the leg is red (rc 1) with SIGNATURE; with LEMMA,
# q-compiler must also reject the mutated tree with the keyset-lemma rule.
run_mutant() {
  mrc=0; mutant "$1" "$2" > "$D/$1.out" 2>&1 || mrc=$?
  grep -E '^(MISMATCH|PATCH)' "$D/$1.out" | head -6 | cut -c1-220 | sed "s/^/  $1: /"
  if [ $mrc -eq 1 ] && grep -Fq -- "$3" "$D/$1.out"; then
    if [ -n "${4:-}" ]; then
      lrc=0; mutant "$1" lemma > "$D/$1.lemma" 2>&1 || lrc=$?
      grep -q 'successor predicate differs from the keyset meaning' "$D/$1.lemma" || { echo "NOT KILLED $1: the keyset lemma accepts it"; return 1; }
      echo "KILLED $1: $2 leg red ($3) and the keyset lemma rejects it"
    else
      echo "KILLED $1: $2 leg red ($3)"
    fi
  else
    echo "NOT KILLED $1 (rc=$mrc; signature '$3')"; return 1
  fi
}
# The mutants run in parallel (own scratch tree, own databases); each writes $D/ID.res.
for spec in \
  "QM-07|page|MISMATCH pg created_asc tenant_id=10,lim=60 row |" \
  "QM-20a|page|MISMATCH pg page_fwd tenant_id=10,c=1,i=1,lim=20 row |lemma" \
  "QM-20b|page|MISMATCH pg page_fwd tenant_id=10,c=null,i=2002,lim=20 row |lemma" \
  "QM-20c|page|MISMATCH pg page_bwd tenant_id=10,c=1,i=1,lim=20 row |lemma" \
  "QM-20d|page|MISMATCH pg page_bwd tenant_id=10,c=null,i=2002,lim=20 row |lemma" \
  "QM-35|pg|MISMATCH pg by_prio tenant_id=10,lim=12 row |" \
  "QM-08p|explain|Index Cond: (ROW(rnk, id) > ROW(?, ?))|"; do
  id=${spec%%|*}; rest=${spec#*|}; leg=${rest%%|*}; rest=${rest#*|}; sig=${rest%%|*}; lem=${rest#*|}
  ( run_mutant "$id" "$leg" "$sig" "$lem" > "$D/$id.res" 2>&1; echo "rc=$?" >> "$D/$id.res" ) &
done
wait
bad=0
for id in QM-07 QM-20a QM-20b QM-20c QM-20d QM-35 QM-08p; do
  sed '$d' "$D/$id.res"
  tail -1 "$D/$id.res" | grep -qx 'rc=0' || bad=1
done
[ $bad -eq 0 ] || fail "a pagination mutant was not killed"
echo "PASS pagination (G2-24′): policy, page, pg and explain legs green; QM-07, QM-20a-d, QM-35, QM-08p killed ($(( $(date +%s) - t0 )) s)"
