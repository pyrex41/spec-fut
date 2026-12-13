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
LC_ALL=C initdb -D "$pgdata" --auth=trust --no-locale --encoding=UTF8 >/dev/null
if ! pg_ctl -D "$pgdata" -l "$pgdata/server.log" \
  -o "-k $pgsock -h '' -p 5432 -c dynamic_shared_memory_type=mmap" \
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
#       harness's expected outcome (ok, 23514 on <col>__range, or 22003).
# typed_roundtrip ROOT DB DIR returns 0 (all equal), 1 (a MISMATCH line printed) or 2 (harness).
F=compiler/test-fixtures/q-import-schema.json
if command -v sha256sum >/dev/null 2>&1; then FSHA=$(sha256sum "$F" | cut -d' ' -f1); else FSHA=$(shasum -a 256 "$F" | cut -d' ' -f1); fi
SRC=$(pwd)
racket checks/pg-typed-diff.rkt "$F" "$FSHA" tenant "$out/typed-x" > "$out/typed-x.out"
cat "$out/typed-x.out"
grep -q '^pg-typed-diff: 8 tables, 47 columns, ' "$out/typed-x.out" ||
  { echo "FAIL postgres: the typed round trip harness did not cover 8 tables / 47 columns" >&2; exit 1; }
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
  [ "$(wc -l < "$d/map.rendered" | tr -d ' ')" = 47 ] || { echo "MISMATCH map: not 47 rendered columns"; return 1; }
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
# the rendered constraints; each labelled violator's INSERT gives its labelled SQLSTATE and
# constraint (23514 CHECK, 23503 FK; 22008 / 22P02 where the PG type itself rejects the value).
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
psql -X -q -v ON_ERROR_STOP=1 -d fg_legacy -f "$L/schema_pg_legacy.sql"
psql -X -q -v ON_ERROR_STOP=1 -d fg_legacy -f "$L/pg-clean.sql" ||
  { echo "FAIL postgres: a clean legacy row is rejected under the legacy constraints" >&2; exit 1; }
cut -f2,3 "$L/constraints_pg_legacy.tsv" | LC_ALL=C sort > "$L/constraints.rendered"
psql -X -A -t -F '	' -v ON_ERROR_STOP=1 -d fg_legacy -c "SELECT conrelid::regclass::text, conname FROM pg_constraint
  WHERE contype IN ('c', 'f', 'p') AND connamespace = 'public'::regnamespace AND conname NOT LIKE '%\_\_range'" |
  LC_ALL=C sort > "$L/constraints.catalog"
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

echo "PASS NULL corpus: Q-conc == PostgreSQL$(command -v sqlite3 >/dev/null 2>&1 && echo ' == SQLite') on $(grep -c '^CASE ' "$n/oracle.out") cases"
echo "PASS Part A: real PostgreSQL CHECK constraints and 100% exact bag equality (Postgres == SQLite == q-core)"
echo "postgres: Part A took $(( $(date +%s) - partA_t0 )) s (S0-pg, queries.json, NULL corpus, typed round trip, QM-10p, Part L legacy)"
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
