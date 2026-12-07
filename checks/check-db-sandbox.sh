#!/bin/sh
# Smoke check: both sandboxes boot, accept SQL over the Unix socket, and expose the semantics Q-IR will model.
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
echo "db-sandbox: postgres + mysql ok"
