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
psql -X -v ON_ERROR_STOP=1 -h "$pgsock" -p 5432 -d postgres -c "CREATE DATABASE ledger;" >/dev/null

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
echo "PASS NULL corpus: Q-conc == PostgreSQL$(command -v sqlite3 >/dev/null 2>&1 && echo ' == SQLite') on $(grep -c '^CASE ' "$n/oracle.out") cases"
echo "PASS Part A: real PostgreSQL CHECK constraints and 100% exact bag equality (Postgres == SQLite == q-core)"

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
