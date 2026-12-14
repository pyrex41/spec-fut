#!/bin/sh
set -eu

out=$(mktemp -d)
pgdata=$(mktemp -d)
pgsock=$(mktemp -d /tmp/pg.XXXXXX 2>/dev/null || mktemp -d "${TMPDIR:-/tmp}/pg.XXXXXX")

cleanup() {
  pg_ctl -D "$pgdata" -m fast -w stop >/dev/null 2>&1 || true
  rm -rf "$pgsock" "$pgdata" "$out"
}
trap cleanup EXIT

# Boot an ephemeral offline PostgreSQL instance over a short Unix domain socket (zero TCP).
# The cluster is thrown away at exit, so durability is off (fsync, synchronous_commit,
# full_page_writes): server-level settings only, none of them S0-pg's per-session variables.
LC_ALL=C initdb -D "$pgdata" --auth=trust --no-locale --encoding=UTF8 --no-sync >/dev/null
if ! pg_ctl -D "$pgdata" -l "$pgdata/server.log" \
  -o "-k $pgsock -h '' -p 5432 -c dynamic_shared_memory_type=mmap -c fsync=off -c synchronous_commit=off -c full_page_writes=off" \
  -w start >/dev/null; then
  cat "$pgdata/server.log" >&2 || true
  exit 1
fi

export PGHOST="$pgsock"
export PGPORT=5432
partA_t0=$(date +%s)
psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d postgres -c "CREATE DATABASE ledger;" >/dev/null

# ---------------------------------------------------------------------------
# S0-pg (G2-21′; checks/lib-s0-pg.sh): the reference session is set PER SESSION through libpq
# startup options (PGOPTIONS), never in postgresql.conf. A fresh S0-pg session passes the assertion;
# a fresh raw session (initdb defaults) must fail it, with mismatches on lock_timeout and DateStyle.
# Every Part A session below gets S0-pg (PGOPTIONS exported), and q_pg_runner asserts it again in
# its own session (S0_PG_CHECK). Part B (the ledger store) runs without it, as before.
# ---------------------------------------------------------------------------
. checks/lib-s0-pg.sh
s0_pg_assert psql_s0 -h "$pgsock" -p 5432 -d ledger || { echo "FAIL postgres: S0-pg assertion on a psql_s0 session" >&2; exit 1; }
if raw=$(s0_pg_assert env PGOPTIONS= psql -h "$pgsock" -p 5432 -d ledger); then
  printf '%s\n' "$raw"; echo "FAIL postgres: raw initdb defaults pass the S0-pg assertion" >&2; exit 1
fi
printf '%s\n' "$raw" | sed 's/^/raw: /'
for v in lock_timeout DateStyle; do
  printf '%s\n' "$raw" | grep -q "^S0-pg MISMATCH $v: " ||
    { echo "FAIL postgres: raw defaults gave no value mismatch on $v" >&2; exit 1; }
done
echo "PASS S0-pg: set per session and asserted (server $(psql_s0 -XAt -h "$pgsock" -p 5432 -d ledger -c 'SHOW server_version')); raw defaults fail it"
export PGOPTIONS="$S0_PG_OPTIONS"

# ---------------------------------------------------------------------------
# Part A: Real PostgreSQL Query Differential Check & CHECK Constraint Qualification
# ---------------------------------------------------------------------------
racket compiler/q-compiler.rkt specs/q-schema.json specs/queries.json "$out"
psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d ledger -f "$out/schema_pg.sql" >/dev/null

# Verify generated CHECK and NOT NULL constraints reject invalid writes inside PostgreSQL.
psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d ledger >/dev/null <<'SQL'
DO $$
BEGIN
  BEGIN
    INSERT INTO accounts VALUES (99, 10, -1, 0, 'neg@test');
    RAISE EXCEPTION 'negative balance accepted';
  EXCEPTION WHEN check_violation THEN NULL;
  END;

  BEGIN
    INSERT INTO accounts VALUES (99, 10, 0, 2, 'badfrozen@test');
    RAISE EXCEPTION 'invalid frozen flag accepted';
  EXCEPTION WHEN check_violation THEN NULL;
  END;

  BEGIN
    INSERT INTO transfers VALUES (999, 10, 1, 2, 0);
    RAISE EXCEPTION 'non-positive transfer amount accepted';
  EXCEPTION WHEN check_violation THEN NULL;
  END;

  BEGIN
    INSERT INTO accounts VALUES (99, 10, 0, 0, NULL);
    RAISE EXCEPTION 'NULL owner_email accepted';
  EXCEPTION WHEN not_null_violation THEN NULL;
  END;
END $$;
SQL

# Seed identical multi-tenant + cyclic/diamond org-hierarchy fixture data.
racket checks/q-oracle.rkt --seed-sql specs/q-schema.json | psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d ledger >/dev/null
racket checks/q-oracle.rkt --plan > "$out/plan.tsv"
racket checks/q-oracle.rkt --expected specs/q-schema.json specs/queries.json > "$out/oracle.out"

pg_cflags=""
pg_ldflags="-lpq"
if command -v pg_config >/dev/null 2>&1; then
  pg_inc=$(pg_config --includedir)
  pg_lib=$(pg_config --libdir)
  pg_cflags="-I$pg_inc"
  pg_ldflags="-L$pg_lib -Wl,-rpath,$pg_lib -lpq"
fi

# shellcheck disable=SC2086
cc -std=c99 -Wall -Wextra -Werror $pg_cflags checks/q_pg_runner.c $pg_ldflags -o "$out/q-pg"
conninfo="host=$pgsock port=5432 dbname=ledger"
"$out/q-pg" "$conninfo" "$out/queries_pg.sql" "$out/plan.tsv" > "$out/pg.out"

# Assert 100% exact bag equality between real PostgreSQL and q-core concrete oracle.
cmp "$out/oracle.out" "$out/pg.out"

# Also assert 100% exact bag equality against real SQLite when sqlite3 is available.
if command -v sqlite3 >/dev/null 2>&1; then
  sqdb="$out/ledger.sqlite"
  sqlite3 "$sqdb" < "$out/schema_sqlite.sql"
  racket checks/q-oracle.rkt --seed-sql specs/q-schema.json | sqlite3 "$sqdb"
  sq_cflags=""
  sq_ldflags="-lsqlite3"
  if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists sqlite3 2>/dev/null; then
    sq_cflags=$(pkg-config --cflags sqlite3)
    sq_ldflags=$(pkg-config --libs sqlite3)
  fi
  # shellcheck disable=SC2086
  cc -std=c99 -Wall -Wextra -Werror $sq_cflags checks/q_sqlite_runner.c $sq_ldflags -o "$out/q-sqlite"
  "$out/q-sqlite" "$sqdb" "$out/queries_sqlite.sql" "$out/plan.tsv" > "$out/sqlite.out"
  cmp "$out/sqlite.out" "$out/pg.out"
fi

# G2-20 NULL/3VL corpus (checks/qnull, see check-query.sh step 6) in its own database:
# q-interp under Q-conc == PostgreSQL exactly (and == SQLite when sqlite3 is present),
# NULL printed as \N by the oracle and both runners.
n="$out/qnull"
psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d postgres -c "CREATE DATABASE qnull;" >/dev/null
racket compiler/q-compiler.rkt checks/qnull/schema.json checks/qnull/queries.json "$n"
psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d qnull -f "$n/schema_pg.sql" >/dev/null
racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --seed-sql checks/qnull/schema.json | psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d qnull >/dev/null
racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --plan > "$n/plan.tsv"
racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --expected checks/qnull/schema.json checks/qnull/queries.json > "$n/oracle.out"
"$out/q-pg" "host=$pgsock port=5432 dbname=qnull" "$n/queries_pg.sql" "$n/plan.tsv" > "$n/pg.out"
grep -q '\\N' "$n/oracle.out" || { echo "NULL corpus: no NULL cell in the expected answers (vacuous)" >&2; exit 1; }
cmp "$n/oracle.out" "$n/pg.out"
if command -v sqlite3 >/dev/null 2>&1; then
  sqlite3 "$n/qnull.sqlite" < "$n/schema_sqlite.sql"
  racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --seed-sql checks/qnull/schema.json | sqlite3 "$n/qnull.sqlite"
  "$out/q-sqlite" "$n/qnull.sqlite" "$n/queries_sqlite.sql" "$n/plan.tsv" > "$n/sqlite.out"
  cmp "$n/sqlite.out" "$n/pg.out"
fi
# G2-21′ typed round trip over the FG-shaped q-import fixture (synthetic; lane rule, G2-DAG §0.8):
# q-compiler --pg-typed renders every column (q-render.rkt, checked) into its own database;
#   (a) information_schema.columns == the rendered map (type, udt, length, precision and scale,
#       datetime precision, nullability), all 47 columns of the 8 tables;
#   (b) the `__range` CHECKs in pg_constraint == the set checks/pg-typed-diff.rkt derives from
#       q-import's types alone (every unsigned and narrow int);
#   (c) every enum's labels, in pg_enum order, == the declaration order;
#   (d) every boundary probe (lo, hi, lo-1, hi+1 per int column; 2^31 for int unsigned) gives the
#       harness's expected outcome (ok, 23514 on <col>__range, or 22003);
#   (e) G2-22b′: the primary and unique keys in pg_constraint == keys.expected (a text column of a key
#       replaced by its generated <col>__k), the map holds the 47 columns plus keycols.expected's key
#       columns, and the dup probes give 23505 on the unique key exactly when q-coll's key says equal.
# typed_roundtrip ROOT DB DIR returns 0 (all equal), 1 (a MISMATCH line printed) or 2 (harness).
F=compiler/test-fixtures/q-import-schema.json
if command -v sha256sum >/dev/null 2>&1; then FSHA=$(sha256sum "$F" | cut -d' ' -f1); else FSHA=$(shasum -a 256 "$F" | cut -d' ' -f1); fi
SRC=$(pwd)
racket checks/pg-typed-diff.rkt "$F" "$FSHA" tenant "$out/typed-x" > "$out/typed-x.out"
cat "$out/typed-x.out"
grep -q '^pg-typed-diff: 8 tables, 47 columns, ' "$out/typed-x.out" ||
  { echo "FAIL postgres: the typed round trip harness did not cover 8 tables / 47 columns" >&2; exit 1; }
grep -Fxq 'issue.issue_project_name_unique dup "abc"/"ABC " 23505 issue_project_name_unique' "$out/typed-x/probe.expected" ||
  { echo "FAIL postgres: no G2-22b′ dup probe on issue_project_name_unique" >&2; exit 1; }
grep -Fxq 'issue.proj_seq_num 2147483648 ok' "$out/typed-x/probe.expected" ||
  { echo "FAIL postgres: no 2^31 probe on issue.proj_seq_num (int unsigned)" >&2; exit 1; }
typed_cmp() { # NAME EXPECTED GOT
  if cmp -s "$2" "$3"; then echo "typed: $1 equal ($(wc -l < "$2" | tr -d ' ') lines)"; return 0; fi
  diff "$2" "$3" | sed -n -e "s/^< /MISMATCH $1 expected: /p" -e "s/^> /MISMATCH $1 got: /p"
  return 1
}
typed_roundtrip() {
  root=$1 db=$2 d=$3 x="$out/typed-x" rc=0
  mkdir -p "$d"
  psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE $db;" || return 2
  (cd "$root" && racket compiler/q-compiler.rkt --pg-typed "$SRC/$F" "$FSHA" tenant "$d") || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$d/schema_pg_typed.sql" > "$d/load.log" 2>&1 ||
    { echo "MISMATCH load: $(head -3 "$d/load.log")"; return 1; }
  LC_ALL=C sort "$d/columns_pg_typed.tsv" > "$d/map.rendered"
  nmap=$((47 + $(wc -l < "$x/keycols.expected" | tr -d ' ')))
  [ "$(wc -l < "$d/map.rendered" | tr -d ' ')" = $nmap ] || { echo "MISMATCH map: not $nmap rendered columns"; return 1; }
  psql -X -A -t -F '	' -v ON_ERROR_STOP=1 -d "$db" -c "SELECT table_name, column_name, data_type, udt_name,
      coalesce(character_maximum_length::text, '-'), coalesce(numeric_precision::text, '-'),
      coalesce(numeric_scale::text, '-'), coalesce(datetime_precision::text, '-'), is_nullable
    FROM information_schema.columns WHERE table_schema = 'public'" | LC_ALL=C sort > "$d/map.catalog" || return 2
  typed_cmp map "$d/map.rendered" "$d/map.catalog" || rc=1
  psql -X -A -t -F '	' -v ON_ERROR_STOP=1 -d "$db" -c "SELECT conrelid::regclass::text, conname FROM pg_constraint
    WHERE contype = 'c' AND conname LIKE '%\_\_range'" | LC_ALL=C sort > "$d/ranges.catalog" || return 2
  typed_cmp ranges "$x/ranges.expected" "$d/ranges.catalog" || rc=1
  psql -X -A -t -F '	' -v ON_ERROR_STOP=1 -d "$db" -c "SELECT c.table_name, c.column_name,
      string_agg(e.enumlabel, ',' ORDER BY e.enumsortorder)
    FROM information_schema.columns c JOIN pg_type t ON t.typname = c.udt_name JOIN pg_enum e ON e.enumtypid = t.oid
    WHERE c.table_schema = 'public' GROUP BY 1, 2" | LC_ALL=C sort > "$d/enums.catalog" || return 2
  typed_cmp enums "$x/enums.expected" "$d/enums.catalog" || rc=1
  psql -X -A -t -F '	' -v ON_ERROR_STOP=1 -d "$db" -c "SELECT c.conrelid::regclass::text, c.conname, c.contype,
      string_agg(a.attname, ',' ORDER BY k.ord)
    FROM pg_constraint c CROSS JOIN LATERAL unnest(c.conkey) WITH ORDINALITY AS k(attnum, ord)
    JOIN pg_attribute a ON a.attrelid = c.conrelid AND a.attnum = k.attnum
    WHERE c.contype IN ('p', 'u') AND c.connamespace = 'public'::regnamespace GROUP BY 1, 2, 3" | LC_ALL=C sort > "$d/keys.catalog" || return 2
  typed_cmp keys "$x/keys.expected" "$d/keys.catalog" || rc=1
  psql -X -q -A -t -v ON_ERROR_STOP=1 -d "$db" -f "$x/probe.sql" > "$d/probe.got" || return 2
  typed_cmp probe "$x/probe.expected" "$d/probe.got" || rc=1
  return $rc
}
trc=0
typed_roundtrip "$SRC" fg_typed "$out/typed" || trc=$?
[ $trc -eq 0 ] || { echo "FAIL postgres: typed round trip (rc=$trc)" >&2; exit 1; }
echo "PASS typed round trip: $(sed 's/^pg-typed-diff: //' "$out/typed-x.out")"

# QM-10′ (checks/mutants/QM-10p.patch): `int unsigned` rendered `integer` with no `__range` CHECK, in
# a scratch copy (patch -F0, exactly its one target file). The round trip must go red on the 2^31
# probe of issue.proj_seq_num and on the missing proj_seq_num__range; anything else fails the check.
M="$out/qm10"
mkdir -p "$M"
cp -R compiler checks specs "$M/"
chmod -R u+w "$M"
(cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/QM-10p.patch") || { echo "FAIL postgres: QM-10p.patch does not apply" >&2; exit 1; }
[ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks")" = "Files $SRC/compiler/q-render.rkt and $M/compiler/q-render.rkt differ" ] ||
  { echo "FAIL postgres: QM-10p.patch changed more than compiler/q-render.rkt" >&2; exit 1; }
mrc=0
typed_roundtrip "$M" fg_typed_qm10 "$out/typed-qm10" > "$out/qm10.out" 2>&1 || mrc=$?
sed 's/^/  QM-10p: /' "$out/qm10.out" | head -20
if [ $mrc -eq 1 ] && grep -Fxq 'MISMATCH probe got: issue.proj_seq_num 2147483648 22003 -' "$out/qm10.out" \
   && grep -q '^MISMATCH ranges expected: issue	proj_seq_num__range$' "$out/qm10.out"; then
  echo "KILLED QM-10p (QM-10′): the 2^31 row on int unsigned goes red in the typed round trip"
else
  echo "FAIL postgres: NOT KILLED QM-10p (rc=$mrc)" >&2; exit 1
fi

# ---------------------------------------------------------------------------
# Part L (G2-28′; G2-DAG-PG row G2-28′): the legacy-row contract, DB-neutral, through
# compiler/legacy.rkt (checked; this is its differential). checks/legacy-audit.rkt (untrusted):
#   (a) over the seeded source dump checks/legacy/seed.tsv (OUTFILE shape, hand-labelled), each
#       audit of checks/legacy/contract.json counts exactly the labelled violators (count and rows),
#       for LR-01..12, LR-14, LR-15; every decoder outcome is the one the policy names (codec-ref);
#       some counted verdict is U; every is-null column has a clean NULL row;
#   (b) the PG expectations of the labels agree with legacy.rkt's disposition and constraint set.
# Then the schema-enforced leg, in its own database under S0-pg: the typed DDL (q-compiler
# --pg-typed) plus legacy.rkt's constraints load; every clean row loads; the catalog holds exactly
# the rendered constraints (besides the typed DDL's own, taken from the catalog before the legacy
# load: its `__range`, `__bmp` and `__date` CHECKs and, since G2-22b′, its <table>_pkey primary
# keys, the LR-07 FKs' targets, checked by the typed round trip); each
# labelled violator's INSERT gives its labelled SQLSTATE and constraint (23514 CHECK, 23503 FK; 22008 / 22P02 where the PG type itself rejects the value).
# QM-12, QM-12b (compiler/legacy.rkt) and LR-M (compiler/codec-ref.rkt) are applied in scratch
# copies as QM-10p is, and each must turn the audit red on its named row.
# ---------------------------------------------------------------------------
L="$out/legacy"
LCON=checks/legacy/contract.json
LSEED=checks/legacy/seed.tsv
racket compiler/q-compiler.rkt --pg-typed "$F" "$FSHA" tenant "$L"
racket compiler/legacy.rkt --pg "$F" "$FSHA" tenant "$LCON" "$L"
lrc=0
racket checks/legacy-audit.rkt "$F" "$FSHA" tenant "$LCON" "$LSEED" "$L" > "$out/legacy-audit.out" 2>&1 || lrc=$?
cat "$out/legacy-audit.out"
[ $lrc -eq 0 ] || { echo "FAIL postgres: legacy audits (rc=$lrc)" >&2; exit 1; }
for id in LR-01 LR-02 LR-03 LR-04 LR-05 LR-06 LR-07 LR-08 LR-09 LR-10 LR-11 LR-12 LR-14 LR-15; do
  grep -q "^legacy-audit: $id count [1-9]" "$out/legacy-audit.out" || { echo "FAIL postgres: no audit count for $id" >&2; exit 1; }
done
psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE fg_legacy;"
psql -X -q -v ON_ERROR_STOP=1 -d fg_legacy -f "$L/schema_pg_typed.sql"
# the typed DDL's own constraints (__range, and G2-23′'s __bmp / __date), taken from the catalog
# before the legacy load, are not legacy constraints; the legacy set is what the load adds
legacy_cons() {
  psql -X -A -t -F '	' -v ON_ERROR_STOP=1 -d fg_legacy -c "SELECT conrelid::regclass::text, conname FROM pg_constraint
    WHERE contype IN ('c', 'f', 'p') AND connamespace = 'public'::regnamespace" | LC_ALL=C sort
}
legacy_cons > "$L/constraints.typed"
psql -X -q -v ON_ERROR_STOP=1 -d fg_legacy -f "$L/schema_pg_legacy.sql"
psql -X -q -v ON_ERROR_STOP=1 -d fg_legacy -f "$L/pg-clean.sql" ||
  { echo "FAIL postgres: a clean legacy row is rejected under the legacy constraints" >&2; exit 1; }
cut -f2,3 "$L/constraints_pg_legacy.tsv" | LC_ALL=C sort > "$L/constraints.rendered"
legacy_cons > "$L/constraints.all"
LC_ALL=C comm -13 "$L/constraints.typed" "$L/constraints.all" > "$L/constraints.catalog"
[ -z "$(LC_ALL=C comm -23 "$L/constraints.typed" "$L/constraints.all")" ] ||
  { echo "FAIL postgres: the legacy load removed a typed-DDL constraint" >&2; exit 1; }
typed_cmp legacy-constraints "$L/constraints.rendered" "$L/constraints.catalog" ||
  { echo "FAIL postgres: the catalog's legacy constraints differ from the rendered set" >&2; exit 1; }
psql -X -q -A -t -v ON_ERROR_STOP=1 -d fg_legacy -f "$L/pg-probe.sql" > "$L/pg-probe.got"
typed_cmp legacy-probe "$L/pg-probe.expected" "$L/pg-probe.got" ||
  { echo "FAIL postgres: the schema-enforced leg differs from the labelled SQLSTATEs" >&2; exit 1; }
for s in 23514 23503 22008 22P02; do
  grep -q " $s " "$L/pg-probe.got" || { echo "FAIL postgres: no $s probe in the schema-enforced leg (vacuous)" >&2; exit 1; }
done
echo "PASS legacy schema-enforced leg: $(grep -c ' 235' "$L/pg-probe.got") violators rejected by a named constraint (23514/23503), $(grep -c ' 22' "$L/pg-probe.got") by the PG type, $(wc -l < "$L/pg-clean.sql" | tr -d ' ') clean rows loaded"
# must-fail: NAME TARGET-FILE EXPECTED-LINE
legacy_mutant() {
  M="$out/lm-$1"
  mkdir -p "$M"
  cp -R compiler checks specs "$M/"
  chmod -R u+w "$M"
  (cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$1.patch") || { echo "FAIL postgres: $1.patch does not apply" >&2; exit 1; }
  [ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks")" = "Files $SRC/$2 and $M/$2 differ" ] ||
    { echo "FAIL postgres: $1.patch changed more than $2" >&2; exit 1; }
  mrc=0
  (cd "$M" && racket checks/legacy-audit.rkt "$F" "$FSHA" tenant "$LCON" "$LSEED" "$M/out") > "$M.log" 2>&1 || mrc=$?
  if [ $mrc -eq 1 ] && grep -Fxq "$3" "$M.log"; then
    echo "KILLED $1 ($(grep -c '^MISMATCH' "$M.log") mismatches): $3"
  else
    sed 's/^/  '"$1"': /' "$M.log" | head -20
    echo "FAIL postgres: NOT KILLED $1 (rc=$mrc)" >&2; exit 1
  fi
}
legacy_mutant QM-12 compiler/legacy.rkt 'MISMATCH LR-02 count expected 2 got 1'
legacy_mutant QM-12b compiler/legacy.rkt 'MISMATCH LR-12 count expected 2 got 3'
legacy_mutant LR-M compiler/codec-ref.rkt 'MISMATCH LR-11 outcome issue#16: expected refuse got mapped'
echo "PASS Part L: legacy audits equal the labels for LR-01..12, LR-14, LR-15; schema-enforced leg; QM-12, QM-12b, LR-M killed"

# ---------------------------------------------------------------------------
# Part C (G2-35′; G2-DAG-PG row G2-35′, G2-DESIGN §4.5, Critic C1): audit-gated citation, through
# compiler/legacy.rkt's classifier and compiler/legacy-cite.rkt (both checked; this is their
# differential). checks/legacy-cite-diff.rkt (untrusted), over Part L's outputs in $L:
#   (1) the in-SQL / row-local classification equals the hand labels of checks/legacy/classify.json;
#   (2) cumulative citation with a final re-verify over checks/legacy/obligations.json (audits over
#       Part L's seed dump): cited sets, levels, classes and evidence statuses equal its labels,
#       written to $L/obligations.json;
#   (3) PGS-1: every schema-enforced citation's constraint is in the PostgreSQL catalog
#       ($L/constraints.catalog) and named by an outcome of the schema-enforced leg ($L/pg-probe.got).
# LR-M2 (compiler/legacy.rkt), LR-M3 and PGS-1 (compiler/legacy-cite.rkt) are applied in scratch
# copies as Part L's mutants are, and each must turn the diff red on its named line.
# ---------------------------------------------------------------------------
LCLS=checks/legacy/classify.json
LOBL=checks/legacy/obligations.json
crc=0
racket checks/legacy-cite-diff.rkt "$F" "$FSHA" tenant "$LCON" "$LCLS" "$LOBL" "$L" > "$out/legacy-cite.out" 2>&1 || crc=$?
cat "$out/legacy-cite.out"
[ $crc -eq 0 ] || { echo "FAIL postgres: legacy citation (rc=$crc)" >&2; exit 1; }
# must-fail: NAME TARGET-FILE EXPECTED-LINE
cite_mutant() {
  M="$out/cm-$1"
  mkdir -p "$M/out"
  cp -R compiler checks specs "$M/"
  chmod -R u+w "$M"
  (cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$1.patch") || { echo "FAIL postgres: $1.patch does not apply" >&2; exit 1; }
  [ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks")" = "Files $SRC/$2 and $M/$2 differ" ] ||
    { echo "FAIL postgres: $1.patch changed more than $2" >&2; exit 1; }
  cp -R "$L/dump" "$M/out/dump"
  cp "$L/constraints_pg_legacy.tsv" "$L/constraints.catalog" "$L/pg-probe.got" "$M/out/"
  mrc=0
  (cd "$M" && racket checks/legacy-cite-diff.rkt "$F" "$FSHA" tenant "$LCON" "$LCLS" "$LOBL" "$M/out") > "$M.log" 2>&1 || mrc=$?
  if [ $mrc -eq 1 ] && grep -Fxq "$3" "$M.log"; then
    echo "KILLED $1 ($(grep -c '^MISMATCH' "$M.log") mismatches): $3"
  else
    sed 's/^/  '"$1"': /' "$M.log" | head -20
    echo "FAIL postgres: NOT KILLED $1 (rc=$mrc)" >&2; exit 1
  fi
}
cite_mutant LR-M2 compiler/legacy.rkt 'MISMATCH classify filter-state LR-11: expected in-sql got row-local'
cite_mutant LR-M3 compiler/legacy-cite.rkt 'MISMATCH cite OB-M3: cited expected ("LR-90") got ()'
cite_mutant PGS-1 compiler/legacy-cite.rkt 'MISMATCH PGS-1 OB-BOOL LR-03: project.show_issue_lessons_learned__lr03 is not in the PG catalog'
echo "PASS Part C: classifier equals the labels; cumulative citation re-verified with the cited set; PGS-1 validated; LR-M2, LR-M3, PGS-1 killed"

# ---------------------------------------------------------------------------
# G2-23′ strict corpus (checks/qstrict; G2-DAG-PG row G2-23′): DML error classes with post-state.
# checks/qstrict.rkt (untrusted harness) renders, from checks/qstrict/{schema,corpus}.json:
#   schema.sql    q-render typed DDL (__range, __bmp, __date CHECKs) + named PK/UNIQUE/FK;
#   env.sql       every (class, SQLSTATE) of compiler/sql-classes.rktd raised and caught by its PG
#                 condition name (env rows deadlock/lock-wait-timeout/statement-timeout included);
#   script.tsv    per case: reset, seed, BEGIN, the transaction through q-render render-pg-tx
#                 (SAVEPOINT / RELEASE / ROLLBACK TO around each `continue` statement), COMMIT, dump;
#   expected.txt  q-interp q-tx under Q-conc: per statement ok or SqlErr(S); "PROBE 25P02" and a
#                 full rollback after a statement that fails the op (A6); the post-state;
#   coverage.txt  cases whose declared class is in no statement's S (must be empty).
# q_pg_runner --tx runs the script (SQLSTATE and constraint name per error); `compare` requires
# PG's class in classes(S) and every other line equal (outcome, probe, post-state rows).
# strict_run ROOT DB DIR [CORPUS-DIR] returns 0 (equal), 1 (a MISMATCH printed) or 2 (harness);
# CORPUS-DIR (default checks/qstrict) holds schema.json and corpus.json.
# ---------------------------------------------------------------------------
strict_run() {
  root=$1 db=$2 d=$3 cdir=${4:-checks/qstrict} rc=0
  mkdir -p "$d"
  (cd "$root" && racket checks/qstrict.rkt render "$SRC/$cdir/schema.json" "$SRC/$cdir/corpus.json" "$d") \
    > "$d/render.out" 2>&1 || { cat "$d/render.out"; return 2; }
  cat "$d/render.out"
  if [ -s "$d/coverage.txt" ]; then cat "$d/coverage.txt"; rc=1; fi
  psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE $db;" || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$d/schema.sql" > "$d/load.log" 2>&1 || { cat "$d/load.log"; return 2; }
  if ! psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$d/env.sql" > "$d/env.log" 2>&1; then
    echo "MISMATCH env: $(grep -m1 ERROR "$d/env.log")"; rc=1
  fi
  "$out/q-pg" --tx "host=$pgsock port=5432 dbname=$db" "$d/script.tsv" > "$d/pg.out" 2> "$d/pg.err" ||
    { cat "$d/pg.err"; return 2; }
  crc=0
  (cd "$root" && racket checks/qstrict.rkt compare "$d/expected.txt" "$d/pg.out") > "$d/compare.out" 2>&1 || crc=$?
  cat "$d/compare.out"
  [ $crc -eq 0 ] || { [ $crc -eq 1 ] && rc=1; } || return 2
  return $rc
}
src=0
strict_run "$SRC" qstrict "$out/qstrict" > "$out/qstrict.out" 2>&1 || src=$?
cat "$out/qstrict.out"
[ $src -eq 0 ] || { echo "FAIL postgres: strict corpus (rc=$src)" >&2; exit 1; }
grep -q '^PROBE 25P02$' "$out/qstrict/pg.out" ||
  { echo "FAIL postgres: no fail-mode case shows 25P02 on the next statement" >&2; exit 1; }
grep -q '^STMT [0-9]* err ' "$out/qstrict/pg.out" ||
  { echo "FAIL postgres: the strict corpus raised no error" >&2; exit 1; }
echo "PASS strict corpus: $(grep -c '^CASE ' "$out/qstrict/expected.txt") cases equal (PG class in classes(S), equal post-state); $(grep -c '^DO ' "$out/qstrict/env.sql") class SQLSTATEs caught by PG condition name"

# The must-fail controls of the row, each in a scratch copy (patch -F0, exactly its one target
# file), each killed by the strict corpus with its own signature:
#   QM-06   q-render casts a literal to varchar(n): PG truncates silently, q-interp says too-long;
#   QM-15   q-interp models too-long as truncation: PG raises 22001 (and the case's class goes);
#   QM-40p  q-render drops the savepoint of a `continue` statement: PG answers 25P02 to the next
#           statement where q-interp continues (QM-40′);
#   SC-1    compiler/sql-classes.rktd gives dup-key a wrong SQLSTATE: PG's 23505 is in no class;
#   PGA-1   q-render renders add/sub without the numeric casts: PG adds in the operand type
#           (int4 + int4 overflows, 22003) where q-interp adds exactly (case int_sum_exact).
strict_mutant() { # ID PATCH TARGET SIGNATURE [CORPUS-DIR]
  M="$out/m-$1"
  mkdir -p "$M"
  cp -R compiler checks specs "$M/"
  chmod -R u+w "$M"
  (cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$2") || { echo "FAIL postgres: $2 does not apply" >&2; exit 1; }
  [ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks")" = "Files $SRC/$3 and $M/$3 differ" ] ||
    { echo "FAIL postgres: $2 changed more than $3" >&2; exit 1; }
  mrc=0
  strict_run "$M" "qs_$(printf '%s' "$1" | tr 'A-Z-' 'a-z_')" "$M/qs" "${5:-checks/qstrict}" > "$M/run.out" 2>&1 || mrc=$?
  grep -E '^(MISMATCH|qstrict)' "$M/run.out" | head -8 | sed "s/^/  $1: /"
  if [ $mrc -eq 1 ] && grep -Fq -- "$4" "$M/run.out"; then
    echo "KILLED $1: ${5:-checks/qstrict} red ($(grep -c '^MISMATCH' "$M/run.out") mismatch line(s))"
  else
    echo "FAIL postgres: NOT KILLED $1 (rc=$mrc; signature '$4')" >&2; exit 1
  fi
}
strict_mutant QM-06 QM-06.patch compiler/q-render.rkt '[too_long_fail] STMT 1 err too-long | got: STMT 1 ok'
strict_mutant QM-15 QM-15.patch compiler/q-interp.rkt '[too_long_fail] STMT 1 ok | got: STMT 1 err 22001 -'
strict_mutant QM-40p QM-40p.patch compiler/q-render.rkt '[dup_key_savepoint] STMT 3 ok | got: STMT 3 err 25P02 -'
strict_mutant SC-1 SC-1.patch compiler/sql-classes.rktd 'got: STMT 2 err 23505 item_slot_unique (class #f)'
strict_mutant PGA-1 PGA-1.patch compiler/q-render.rkt '[int_sum_exact] STMT 2 ok | got: STMT 2 err 22003 -'

# ---------------------------------------------------------------------------
# G2-40′ lock corpus (checks/qlock; G2-DAG-PG row G2-40′): `lock` as a PostgreSQL advisory lock
# with value semantics. checks/qstrict.rkt lock-render writes, from checks/qstrict/schema.json and
# checks/qlock/corpus.json, schema.sql (+ q-render's q_lock function), script.tsv (session B holds
# the case's `elsewhere` keys; BEGIN; render-pg-op; COMMIT; pg-lock-release-all after the outcome
# on both paths; a "held" probe by B for every key taken and the session's advisory-lock count) and
# expected.txt (q-interp q-tx-locks under Q-conc). The corpus decides the variant: session-level,
# released after the outermost end (an xact lock is freed by ROLLBACK TO: LK-X below). Cases (a)
# busy -> 0 with the next statement ok, (b) op savepoint RELEASE and a later ROLLBACK TO keep the
# lock, (c) counted re-entry held to COMMIT / ROLLBACK then free, (d) lock_timeout equals S0-pg
# after the acquired and the busy path, (e) two templates, one param, no contention; after every
# case the session holds no advisory lock (a pooled connection returns clean).
# lock_run ROOT DB DIR returns 0 (equal), 1 (a MISMATCH printed) or 2 (harness).
# ---------------------------------------------------------------------------
S0_LT=$(printf '%s\n' "$S0_PG_EXPECTED" | sed -n 's/^lock_timeout=//p')
[ -n "$S0_LT" ] || { echo "FAIL postgres: no lock_timeout in S0_PG_EXPECTED" >&2; exit 1; }
lock_run() {
  root=$1 db=$2 d=$3 rc=0
  mkdir -p "$d"
  (cd "$root" && racket checks/qstrict.rkt lock-render "$SRC/checks/qstrict/schema.json" "$SRC/checks/qlock/corpus.json" "$S0_LT" "$d") \
    > "$d/render.out" 2>&1 || { cat "$d/render.out"; return 2; }
  cat "$d/render.out"
  psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE $db;" || return 2
  psql -X -q -v ON_ERROR_STOP=1 -d "$db" -f "$d/schema.sql" > "$d/load.log" 2>&1 || { cat "$d/load.log"; return 2; }
  "$out/q-pg" --tx "host=$pgsock port=5432 dbname=$db" "$d/script.tsv" > "$d/pg.out" 2> "$d/pg.err" ||
    { cat "$d/pg.err"; return 2; }
  crc=0
  (cd "$root" && racket checks/qstrict.rkt compare "$d/expected.txt" "$d/pg.out") > "$d/compare.out" 2>&1 || crc=$?
  cat "$d/compare.out"
  [ $crc -eq 0 ] || { [ $crc -eq 1 ] && rc=1; } || return 2
  return $rc
}
lrc=0
lock_run "$SRC" qlock "$out/qlock" > "$out/qlock.out" 2>&1 || lrc=$?
cat "$out/qlock.out"
[ $lrc -eq 0 ] || { echo "FAIL postgres: lock corpus (rc=$lrc)" >&2; exit 1; }
for want in '^LOCK 1 0$' '^HELD seq 10 held$' '^HELD seq 11 free$' '^OUTCOME rollback 3$' "^LOCK_TIMEOUT $S0_LT\$" '^ADVISORY 0$'; do
  grep -q "$want" "$out/qlock/pg.out" || { echo "FAIL postgres: lock corpus shows no line /$want/" >&2; exit 1; }
done
echo "PASS lock corpus: $(grep -c '^CASE ' "$out/qlock/expected.txt") cases equal (busy 0 as a value, savepoint RELEASE / ROLLBACK TO keep the lock, re-entry to the outermost end, lock_timeout restored, no cross-template contention, no advisory lock left)"

# The row's must-fail controls (scratch copies, patch -F0, exactly one target file), each killed by
# the lock corpus with its own signature:
#   QM-37p  q-interp models busy as SqlErr(lock-wait-timeout): PG's q_lock returns 0 (QM-37′);
#   QM-38   q-interp frees the locks taken inside an op savepoint at its RELEASE / ROLLBACK TO;
#   QM-39p  q-render hashes the key to one int8 with a seeded collision (template id mod 2):
#           templates 1 and 3 with param 13 contend (QM-39′, case e);
#   LT-1    q-render's q_lock does not restore lock_timeout on the acquired path (case d);
#   LK-X    q-render takes pg_advisory_xact_lock: ROLLBACK TO frees it (case b; the variant choice).
lock_mutant() { # ID PATCH TARGET SIGNATURE
  M="$out/m-$1"
  mkdir -p "$M"
  cp -R compiler checks specs "$M/"
  chmod -R u+w "$M"
  (cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$2") || { echo "FAIL postgres: $2 does not apply" >&2; exit 1; }
  [ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks")" = "Files $SRC/$3 and $M/$3 differ" ] ||
    { echo "FAIL postgres: $2 changed more than $3" >&2; exit 1; }
  mrc=0
  lock_run "$M" "ql_$(printf '%s' "$1" | tr 'A-Z-' 'a-z_')" "$M/ql" > "$M/run.out" 2>&1 || mrc=$?
  grep -E '^(MISMATCH|qstrict|qlock)' "$M/run.out" | head -8 | sed "s/^/  $1: /"
  if [ $mrc -eq 1 ] && grep -Fq -- "$4" "$M/run.out"; then
    echo "KILLED $1: lock corpus red ($(grep -c '^MISMATCH' "$M/run.out") mismatch line(s))"
  else
    echo "FAIL postgres: NOT KILLED $1 (rc=$mrc; signature '$4')" >&2; exit 1
  fi
}
lock_mutant QM-37p QM-37p.patch compiler/q-interp.rkt '[busy_value] STMT 1 err lock-wait-timeout | got: LOCK 1 0'
lock_mutant QM-38 QM-38.patch compiler/q-interp.rkt '[savepoint_release] HELD seq 8 free | got: HELD seq 8 held'
lock_mutant QM-39p QM-39p.patch compiler/q-render.rkt '[two_templates] LOCK 1 1 | got: LOCK 1 0'
lock_mutant LT-1 LT-1.patch compiler/q-render.rkt "[reentry_commit] LOCK_TIMEOUT $S0_LT | got: LOCK_TIMEOUT 200ms"
lock_mutant LK-X LK-X.patch compiler/q-render.rkt '[rollback_to_enclosing] HELD seq 10 held | got: HELD seq 10 free'

# G2-22b′ collation on PostgreSQL (checks/check-pg-coll.sh): the total cross-check of the generated key
# functions (compiler/coll-pg.rkt, checked) against q-coll, no_ctl ordering, the collation corpus
# checks/qcoll (Q-conc == PostgreSQL; SQLite collation is unsupported; G2-26′'s `contains` cases), dup-key
# 23505 on <col>__k, and the mutants CP-1, QM-03, QM-05, QM-44, CP-3, QM-16b killed.
sh checks/check-pg-coll.sh "$out/q-pg" "$out/coll"

# G2-24′ order, keyset and LIMIT on PostgreSQL (checks/check-pg-page.sh): the 2002-row pagination corpus
# checks/qpage Q-conc == PostgreSQL == SQLite as lists, the PG-only enum (7b) and collated-key corpus, the
# pinned EXPLAIN shapes checks/golden/explain-pg.txt, and QM-07, QM-20a-d, QM-35, QM-08p killed.
command -v sqlite3 >/dev/null 2>&1 || { echo "FAIL postgres: the pagination legs need sqlite3" >&2; exit 1; }
sh checks/check-pg-page.sh "$out/q-pg" "$out/q-sqlite" "$out/page"

# ---------------------------------------------------------------------------
# G2-39′ transaction corpus (checks/qtx; G2-DAG-PG row G2-39′): the same harness, suite tx.
# q-interp q-tx under Q-conc vs PostgreSQL 19 under S0-pg (READ COMMITTED), each statement rendered
# #:result? (affected = changed rows, last-id, the statement's db_clock):
#   identity draws on every attempt and never rolls back (failed_then_good, rollback_then_insert,
#   out_of_range_consumes: DECIDE OPEN 8 for the target, both where PG's type and where the __range
#   CHECK rejects); PATCH with the stored value (patch_identical, patch_dirty: affected 0, no touch);
#   a db_clock per statement (clock_per_statement); column defaults (literal_default); the
#   two-session read -> lock -> MAX under the pinned isolation and its REPEATABLE READ non-vacuity
#   twin (read_lock_max_rc / _rr); c7-code-twice (RC, quiet, RR), c7-max-vs-desc-first and LR-09c
#   as engine observations. Must-fail controls, each in a scratch copy as above:
#   QM-41   q-interp rolls the counter back with the transaction;
#   QM-42   q-interp counts matched rows as `affected`;
#   QM-49   q-render renders the db-clock default as now() (the transaction start);
#   PGI-1   q-render draws the identity by DEFAULT inside the insert (PG folds a literal's
#           conversion at plan time, before nextval: no draw on that error).
# ---------------------------------------------------------------------------
trc=0
strict_run "$SRC" qtx "$out/qtx" checks/qtx > "$out/qtx.out" 2>&1 || trc=$?
cat "$out/qtx.out"
[ $trc -eq 0 ] || { echo "FAIL postgres: transaction corpus (rc=$trc)" >&2; exit 1; }
grep -q '^RESULT [0-9]* 0 ' "$out/qtx/pg.out" && grep -q '^RESULT [0-9]* [1-9][0-9]* [0-9]' "$out/qtx/pg.out" ||
  { echo "FAIL postgres: the transaction corpus shows no changed-rows 0 or no drawn id (vacuous)" >&2; exit 1; }
[ "$(grep -A1 -x 'ROWS A' "$out/qtx/pg.out" | grep -cx 'read committed')" -ge 3 ] ||
  { echo "FAIL postgres: the session cases did not assert READ COMMITTED" >&2; exit 1; }
[ -n "$(sed -n '/^CASE read_lock_max_rc$/,/^END$/p' "$out/qtx/expected.txt" | grep '^7|1|7|')" ] ||
  { echo "FAIL postgres: read_lock_max_rc does not read the concurrently committed row" >&2; exit 1; }
echo "PASS transaction corpus: $(grep -c '^CASE ' "$out/qtx/expected.txt") cases equal (identity, defaults, db_clock, changed rows, update-dirty, two sessions under $(psql -X -A -t -d qtx -c 'SHOW default_transaction_isolation'))"
strict_mutant QM-41 QM-41.patch compiler/q-interp.rkt '[rollback_then_insert] RESULT 3 1 7 @clock3 | got: RESULT 3 1 9 @clock3' checks/qtx
strict_mutant QM-42 QM-42.patch compiler/q-interp.rkt '[patch_identical] RESULT 1 1 - @clock1 | got: RESULT 1 0 - @clock1' checks/qtx
strict_mutant QM-49 QM-49.patch compiler/q-render.rkt '[clock_per_statement] 7|1|4|9|\N|1|\N|\N|@clock1|@clock3 | got: 7|1|4|9|\N|1|\N|\N|2' checks/qtx
strict_mutant PGI-1 PGI-1.patch compiler/q-render.rkt '[out_of_range_consumes] RESULT 3 1 9 @clock3 | got: RESULT 3 1 8 @clock3' checks/qtx

# G2-25′ aggregates (checks/check-pg-agg.sh): the aggregate corpus checks/qagg Q-conc == PostgreSQL ==
# SQLite as bags (count, count-col, sum, min, max; keyed and whole-table groups; dependent columns), and
# the plan-dependence demonstration: hand-rendered loose GROUP BYs refused by PostgreSQL with 42803.
sh checks/check-pg-agg.sh "$out/q-pg" "$out/q-sqlite" "$out/agg"

echo "PASS NULL corpus: Q-conc == PostgreSQL$(command -v sqlite3 >/dev/null 2>&1 && echo ' == SQLite') on $(grep -c '^CASE ' "$n/oracle.out") cases"
echo "PASS Part A: real PostgreSQL CHECK constraints and 100% exact bag equality (Postgres == SQLite == q-core)"
echo "postgres: Part A took $(( $(date +%s) - partA_t0 )) s (S0-pg, queries.json, NULL corpus, typed round trip, QM-10p, Part L legacy, strict corpus, QM-06, QM-15, QM-40p, SC-1, PGA-1, lock corpus, QM-37p, QM-38, QM-39p, LT-1, LK-X, collation, pagination, transaction corpus, QM-41, QM-42, QM-49, PGI-1, aggregates)"
unset PGOPTIONS

# ---------------------------------------------------------------------------
# Part B: Real PostgreSQL ledger_store_pg.erl End-to-End & Split-Brain Fencing
# ---------------------------------------------------------------------------
racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$out" specs/ledger-policy.rkt
mkdir -p "$out/v2"
racket compiler/compiler.rkt --module ledger_ref_v2 specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt
racket compiler/rollout-compiler.rkt "$out"

sanitizers=address,undefined
case "$(uname -s):$(uname -r)" in Darwin:27.*) sanitizers=undefined;; esac

cc -std=c99 -Wall -Wextra -Werror -O2 -I"$out" -Iworker \
  -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  worker/worker_app.c worker/platform_posix.c -o "$out/worker-san"
cc -std=c99 -Wall -Wextra -Werror -O2 -I"$out/v2" -Iworker \
  -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  worker/worker_app.c worker/platform_posix.c -o "$out/worker-v2"

# shellcheck disable=SC2086
cc -std=c99 -Wall -Wextra -Werror $pg_cflags runtime/pg_port.c $pg_ldflags -o "$out/pg-port"

erlc -Werror -o "$out" runtime/ledger_wire.erl runtime/ledger_journal.erl runtime/ledger_store.erl \
  "$out/ledger_ref.erl" "$out/v2/ledger_ref_v2.erl" "$out/ledger_rollout.erl" \
  runtime/ledger_transport_port.erl runtime/ledger_ctl.erl runtime/ledger_sup.erl
erlc -Werror -pa "$out" -o "$out" runtime/ledger_store_journal.erl runtime/ledger_store_sim.erl \
  runtime/ledger_store_pg.erl runtime/ledger_pg_port.erl checks/ledger_pg_check.erl

OUT="$out" PG_PORT_BIN="$out/pg-port" PG_CONNINFO="$conninfo" erl -noshell -pa "$out" -eval '
  ledger_pg_check:run(os:getenv("OUT"), os:getenv("PG_PORT_BIN"), os:getenv("PG_CONNINFO")),
  halt().'
