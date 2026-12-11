# PostgreSQL reference session S0-pg: set per session, print and assert every value
# (G2-DAG-PG row G2-21′; RATIFY 2026-12-11 Q1 READ COMMITTED, Q2 PostgreSQL 19).
#
# Source this file, then:
#   S0_PG_OPTIONS            the libpq startup options that set S0-pg in one session. Pass them as
#                            PGOPTIONS to a single client (psql_s0 below, or the q_pg_runner call);
#                            they are never written to postgresql.conf, so S0-pg is per session.
#   psql_s0 [ARGS...]        psql with S0-pg for that one session
#   s0_pg_report CLIENT...   print one "name<TAB>value" line per S0-pg variable
#   s0_pg_assert CLIENT...   print them, then "S0-pg ok" / "S0-pg MISMATCH" per variable;
#                            returns 0 only if every value matches (S0-pg PASS), 1 on any
#                            mismatch, 2 if the query fails
#   S0_PG_CHECK              one SELECT that returns the single cell `ok` in an S0-pg session and
#                            `S0-pg MISMATCH ...` otherwise; q_pg_runner runs it in its own session
#                            and refuses to run a query unless it returns `ok` (fail closed).
# CLIENT is a psql command (psql_s0 for S0-pg, plain `env PGOPTIONS= psql` for raw defaults). Each
# call opens one fresh session.
#
# The expected values are written here independently of S0_PG_OPTIONS.
#   server_version_major  19 (nixpkgs postgresql_19, pgDeps in flake.nix)
#   default_transaction_isolation  read committed (Q1)
#   statement_timeout 0   the analogue of MySQL max_execution_time=0 (E3; prod read 2026-12-07)
#   lock_timeout 50s      pinned to the legacy innodb_lock_wait_timeout=50 (prod read 2026-12-07)
#   DateStyle ISO, YMD    ISO output; YMD input order, as MySQL date literals
# Against raw initdb defaults (lock_timeout 0, DateStyle ISO, MDY, TimeZone from the host) at least
# lock_timeout and DateStyle differ; the check requires both mismatches.

S0_PG_OPTIONS='-c TimeZone=UTC -c default_transaction_isolation=read\ committed -c standard_conforming_strings=on -c client_encoding=UTF8 -c DateStyle=ISO,YMD -c statement_timeout=0 -c lock_timeout=50s'

S0_PG_EXPECTED='server_version_major=19
TimeZone=UTC
default_transaction_isolation=read committed
standard_conforming_strings=on
client_encoding=UTF8
DateStyle=ISO, YMD
statement_timeout=0
lock_timeout=50s'

# SQL expression for one variable
_s0_pg_expr() {
  case "$1" in
    server_version_major) echo "(current_setting('server_version_num')::int / 10000)::text" ;;
    *) echo "current_setting('$1')" ;;
  esac
}

S0_PG_QUERY=$(printf '%s\n' "$S0_PG_EXPECTED" | while IFS='=' read -r _n _v; do
  printf "SELECT '%s', %s UNION ALL\n" "$_n" "$(_s0_pg_expr "$_n")"
done | sed '$ s/ UNION ALL$//')

S0_PG_CHECK="SELECT CASE WHEN $(printf '%s\n' "$S0_PG_EXPECTED" | while IFS='=' read -r _n _v; do
  printf "%s = '%s' AND " "$(_s0_pg_expr "$_n")" "$_v"
done | sed 's/ AND $//') THEN 'ok' ELSE 'S0-pg MISMATCH ' || concat_ws(' | ', $(printf '%s\n' "$S0_PG_EXPECTED" | while IFS='=' read -r _n _v; do
  printf "'%s=' || %s, " "$_n" "$(_s0_pg_expr "$_n")"
done | sed 's/, $//')) END"
export S0_PG_CHECK

psql_s0() {
  PGOPTIONS="$S0_PG_OPTIONS" psql "$@"
}

s0_pg_report() {
  "$@" -X -A -t -F '	' -v ON_ERROR_STOP=1 -c "$S0_PG_QUERY"
}

_s0_pg_get() {
  printf '%s\n' "$_s0_pg_out" | awk -F '\t' -v n="$1" '$1 == n { v = $2; c++ } END { if (c != 1) exit 1; print v }'
}

s0_pg_assert() {
  if ! _s0_pg_out=$(s0_pg_report "$@"); then
    echo "S0-pg ERROR: query failed: $*"
    return 2
  fi
  printf '%s\n' "$_s0_pg_out"
  _s0_pg_bad=0
  _s0_pg_n=0
  while IFS='=' read -r _s0_pg_name _s0_pg_want; do
    [ -n "$_s0_pg_name" ] || continue
    _s0_pg_n=$((_s0_pg_n + 1))
    if ! _s0_pg_got=$(_s0_pg_get "$_s0_pg_name"); then
      echo "S0-pg MISMATCH $_s0_pg_name: expected $_s0_pg_want, got <missing or repeated>"; _s0_pg_bad=1
    elif [ "$_s0_pg_got" = "$_s0_pg_want" ]; then
      echo "S0-pg ok $_s0_pg_name=$_s0_pg_got"
    else
      echo "S0-pg MISMATCH $_s0_pg_name: expected $_s0_pg_want, got $_s0_pg_got"; _s0_pg_bad=1
    fi
  done <<S0PGEOF
$S0_PG_EXPECTED
S0PGEOF
  _s0_pg_rows=$(printf '%s\n' "$_s0_pg_out" | awk 'NF' | wc -l | tr -d ' ')
  if [ "$_s0_pg_n" -ne 8 ] || [ "$_s0_pg_rows" -ne 8 ]; then
    echo "S0-pg MISMATCH row count: expected 8 variables, got $_s0_pg_n expected and $_s0_pg_rows rows"; _s0_pg_bad=1
  fi
  if [ "$_s0_pg_bad" -eq 0 ]; then echo "S0-pg PASS: $*"; return 0; fi
  echo "S0-pg FAIL: $*"
  return 1
}
