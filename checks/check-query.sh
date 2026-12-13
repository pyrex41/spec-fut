#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# 0. One Q-IR semantics (G2-05, QM-18): q-interp.rkt is the only Q-IR evaluator.
sh checks/check-q-single-semantics.sh

# 1. Run Q-IR interpreter and domains, renderer (q-render, G2-21′), collation core (G2-22a), kernel, sequent rules, stratified Datalog, SQL compiler, and CEGIS suites.
raco test compiler/q-schema.rkt compiler/q-interp.rkt compiler/q-dom.rkt compiler/q-core.rkt compiler/q-render.rkt compiler/q-rules.rkt \
  compiler/q-datalog.rkt compiler/q-compiler.rkt compiler/cegis.rkt compiler/q-coll.rkt compiler/coll-pg.rkt

# 2. Compile verified PostgreSQL and SQLite artifacts.
racket compiler/q-compiler.rkt specs/q-schema.json specs/queries.json "$out"

# 2b. G2-27 (F7; PLAN S04): non-interference is over the schema's declared context key. Project NI
# is proved on FG-shaped slice queries and every leak is refuted (checks/q-ni-project.rkt), and
# no `tenant_id` literal is left in the code of q-core.rkt or cegis.rkt (test submodules aside).
racket checks/q-ni-project.rkt checks/q-ni-project.schema.json checks/q-ni-project.queries.json \
  checks/q-ni-project-leaks.queries.json
for f in compiler/q-core.rkt compiler/cegis.rkt; do
  if sed '/^(module+ test/,$d' "$f" | grep -n 'tenant_id' >&2; then
    echo "FAIL: tenant_id literal in the code of $f (G2-27)" >&2; exit 1
  fi
done

# 3. Apply generated SQLite DDL and assert CHECK + NOT NULL constraints fail closed.
db="$out/ledger.sqlite"
sqlite3 "$db" < "$out/schema_sqlite.sql"

if sqlite3 "$db" "INSERT INTO accounts VALUES (99, 10, -1, 0, 'neg@test');" >/dev/null 2>&1; then
  echo "SQLite CHECK failed: negative balance accepted" >&2; exit 1
fi
if sqlite3 "$db" "INSERT INTO accounts VALUES (99, 10, 0, 2, 'badfrozen@test');" >/dev/null 2>&1; then
  echo "SQLite CHECK failed: invalid frozen flag accepted" >&2; exit 1
fi
if sqlite3 "$db" "INSERT INTO transfers VALUES (999, 10, 1, 2, 0);" >/dev/null 2>&1; then
  echo "SQLite CHECK failed: non-positive transfer amount accepted" >&2; exit 1
fi
if sqlite3 "$db" "INSERT INTO accounts VALUES (99, 10, 0, 0, NULL);" >/dev/null 2>&1; then
  echo "SQLite NOT NULL failed: NULL owner_email accepted" >&2; exit 1
fi

# 4. Seed multi-tenant + cyclic/diamond org-hierarchy fixture data and generate oracle expectations.
racket checks/q-oracle.rkt --seed-sql specs/q-schema.json | sqlite3 "$db"
racket checks/q-oracle.rkt --plan > "$out/plan.tsv"
racket checks/q-oracle.rkt --expected specs/q-schema.json specs/queries.json > "$out/oracle.out"

# 5. Execute every generated SQLite query with true positional ?1, ?2 binding and assert 100% exact bag equality.
sq_cflags=""
sq_ldflags="-lsqlite3"
if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists sqlite3 2>/dev/null; then
  sq_cflags=$(pkg-config --cflags sqlite3)
  sq_ldflags=$(pkg-config --libs sqlite3)
fi
# shellcheck disable=SC2086
cc -std=c99 -Wall -Wextra -Werror $sq_cflags checks/q_sqlite_runner.c $sq_ldflags -o "$out/q-sqlite"
"$out/q-sqlite" "$db" "$out/queries_sqlite.sql" "$out/plan.tsv" > "$out/sqlite.out"

cmp "$out/oracle.out" "$out/sqlite.out"

# 6. G2-20 NULL/3VL corpus (checks/qnull): nullable columns, NOT IN / IN with a NULL
#    member, NOT over U, Kleene AND/OR, IS [NOT] NULL ('' is not NULL), a LEFT JOIN
#    anti-join, DISTINCT and GROUP BY over NULL keys, NULL passing a CHECK. q-compiler
#    proves each query's tenant non-interference (and each `opt`) under Q-sym; then
#    q-interp under Q-conc must equal SQLite exactly, NULL printed as \N by both.
n="$out/qnull"
racket compiler/q-compiler.rkt checks/qnull/schema.json checks/qnull/queries.json "$n"
sqlite3 "$n/qnull.sqlite" < "$n/schema_sqlite.sql"
racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --seed-sql checks/qnull/schema.json | sqlite3 "$n/qnull.sqlite"
racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --plan > "$n/plan.tsv"
racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --expected checks/qnull/schema.json checks/qnull/queries.json > "$n/oracle.out"
"$out/q-sqlite" "$n/qnull.sqlite" "$n/queries_sqlite.sql" "$n/plan.tsv" > "$n/sqlite.out"
grep -q '\\N' "$n/oracle.out" || { echo "NULL corpus: no NULL cell in the expected answers (vacuous)" >&2; exit 1; }
cmp "$n/oracle.out" "$n/sqlite.out"
echo "PASS NULL corpus: Q-conc == SQLite on $(grep -c '^CASE ' "$n/oracle.out") cases"
echo "PASS Q-IR Rosette verification, CEGIS loops, SQLite CHECK constraints, and exact bag differential check"
