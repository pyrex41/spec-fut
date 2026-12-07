#!/bin/sh
# Smoke check: both sandboxes boot, accept SQL over the Unix socket, and expose the semantics Q-IR will model.
# The server defaults asserted below (utf8mb4_0900_ai_ci) are not S0; S0 is set per session (checks/lib-s0.sh).
# If the server defaults ever change, this script changes in the same commit.
set -eu
. nix/db-sandbox.sh
trap db_sandbox_stop EXIT
pg_sandbox_start
mysql_sandbox_start
psql -X -v ON_ERROR_STOP=1 -tAc "SELECT (NULL = NULL) IS NULL, 'abc' LIKE 'a%'" | grep -qx 't|t'
# MySQL: three-valued NULL, case-insensitive default collation, LIKE.
out=$(mysql -N -B -e "SELECT (NULL = NULL) IS NULL, 'ABC' = 'abc', 'abc' LIKE 'a%', @@version, @@collation_server, @@skip_networking")
printf '%s\n' "$out"
printf '%s\n' "$out" | grep -q '^1	1	1	8\.0\.[0-9]*	utf8mb4_0900_ai_ci	1$'
# Reference session S0 (G2-01): a fresh mysql_s0 session prints and asserts every S0 value.
. checks/lib-s0.sh
s0_assert mysql_s0 || { echo "FAIL db-sandbox: S0 assertion on a mysql_s0 session" >&2; exit 1; }
# Anti-vacuity, and S0 is per session, not a server default: a fresh raw session (server
# defaults) must fail the same assertion, with a value mismatch on the variables S0 changes.
if raw=$(s0_assert mysql); then
  printf '%s\n' "$raw"; echo "FAIL db-sandbox: raw server defaults pass the S0 assertion" >&2; exit 1
fi
printf '%s\n' "$raw" | sed 's/^/raw: /'
for v in sql_mode collation_connection time_zone; do
  printf '%s\n' "$raw" | grep -q "^S0 MISMATCH $v: " ||
    { echo "FAIL db-sandbox: raw defaults gave no value mismatch on $v" >&2; exit 1; }
done
echo "db-sandbox: postgres + mysql ok"
