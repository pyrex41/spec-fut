#!/bin/sh
# Smoke check: both sandboxes boot, accept SQL over the Unix socket, and expose the semantics Q-IR will model.
# The server defaults asserted below (utf8mb4_0900_ai_ci) are not S0; S0 is set per session (checks/lib-s0.sh).
# If the server defaults ever change, this script changes in the same commit.
# G2-02: both start from the flake's pre-initialized data dirs (SPEC_FUT_PG_DATADIR, SPEC_FUT_MYSQL_DATADIR),
# which db-sandbox.sh verifies against their recorded manifest and server version before starting.
# Setup times are printed for the RUN log; above 30 s prints a FLAG line (a report, not a failure).
set -eu
: "${SPEC_FUT_PG_DATADIR:?db-sandbox check needs the pre-initialized Postgres data dir}"
: "${SPEC_FUT_MYSQL_DATADIR:?db-sandbox check needs the pre-initialized MySQL data dir}"
. nix/db-sandbox.sh
trap db_sandbox_stop EXIT
# Milliseconds since the epoch (GNU date %N; whole seconds if %N is unsupported).
ms() { t=$(date +%s%N); case $t in *N) echo $(( $(date +%s) * 1000 )) ;; *) echo $(( t / 1000000 )) ;; esac; }
setup() {
  t0=$(ms); "$1_sandbox_start"; dt=$(( $(ms) - t0 ))
  echo "db-sandbox: $1 setup ${dt} ms (pre-initialized data dir)"
  [ "$dt" -le 30000 ] || echo "FLAG db-sandbox: $1 setup ${dt} ms is above the 30 s target"
}
setup pg
setup mysql
psql -X -v ON_ERROR_STOP=1 -tAc "SELECT (NULL = NULL) IS NULL, 'abc' LIKE 'a%'" | grep -qx 't|t'
# MySQL: three-valued NULL, case-insensitive default collation, LIKE, and exactly prod's 8.0.46
# (Aurora 3.14.0; G2-00b). A different pinned mysql80 turns this red.
out=$(mysql -N -B -e "SELECT (NULL = NULL) IS NULL, 'ABC' = 'abc', 'abc' LIKE 'a%', @@version, @@collation_server, @@skip_networking")
printf '%s\n' "$out"
printf '%s\n' "$out" | grep -q '^1	1	1	8\.0\.46	utf8mb4_0900_ai_ci	1$'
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
