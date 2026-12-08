# Reference session S0: print and assert every value (G2-DAG G2-01; G2-DESIGN §3.1; Critic C2, C3, C4).
#
# Source this file, then call:
#   s0_report CLIENT [ARGS...]   print one "name<TAB>value" line per S0 variable, plus version
#   s0_assert CLIENT [ARGS...]   print them, then "S0 ok" / "S0 MISMATCH" per variable;
#                                returns 0 only if every value matches (S0 PASS),
#                                1 on any mismatch (S0 FAIL), 2 if the query fails
# CLIENT is a mysql client command: mysql_s0 (nix/db-sandbox.sh) for S0, plain mysql for the raw
# server defaults. Each call opens one fresh session, so S0 is checked per session.
#
# The expected values are written here independently of the SET text in nix/db-sandbox.sh.
# innodb_rollback_on_timeout and innodb_autoinc_lock_mode are server-only: read as @@GLOBAL and
# asserted, never set. Values with prod [OPEN]: time_zone (S0 pin, G2-DESIGN §1.10),
# max_execution_time, innodb_lock_wait_timeout and cte_max_recursion_depth (sandbox defaults).
# Against the raw sandbox defaults, the variables that differ are the three charsets,
# collation_connection, sql_mode (ONLY_FULL_GROUP_BY) and time_zone (SYSTEM); every other value
# equals the server default, so only those tell an S0 session from a raw one.

S0_EXPECTED='
character_set_client utf8mb3
character_set_connection utf8mb3
character_set_results utf8mb3
collation_connection utf8mb3_general_ci
sql_mode STRICT_TRANS_TABLES,NO_ZERO_IN_DATE,NO_ZERO_DATE,ERROR_FOR_DIVISION_BY_ZERO,NO_ENGINE_SUBSTITUTION
time_zone +00:00
group_concat_max_len 1024
div_precision_increment 4
transaction_isolation REPEATABLE-READ
max_execution_time 0
innodb_lock_wait_timeout 50
autocommit 1
cte_max_recursion_depth 1000
innodb_rollback_on_timeout 0
innodb_autoinc_lock_mode 2
'

S0_QUERY="SELECT 'version', CAST(VERSION() AS CHAR)
UNION ALL SELECT 'character_set_client', CAST(@@SESSION.character_set_client AS CHAR)
UNION ALL SELECT 'character_set_connection', CAST(@@SESSION.character_set_connection AS CHAR)
UNION ALL SELECT 'character_set_results', CAST(@@SESSION.character_set_results AS CHAR)
UNION ALL SELECT 'collation_connection', CAST(@@SESSION.collation_connection AS CHAR)
UNION ALL SELECT 'sql_mode', CAST(@@SESSION.sql_mode AS CHAR)
UNION ALL SELECT 'time_zone', CAST(@@SESSION.time_zone AS CHAR)
UNION ALL SELECT 'group_concat_max_len', CAST(@@SESSION.group_concat_max_len AS CHAR)
UNION ALL SELECT 'div_precision_increment', CAST(@@SESSION.div_precision_increment AS CHAR)
UNION ALL SELECT 'transaction_isolation', CAST(@@SESSION.transaction_isolation AS CHAR)
UNION ALL SELECT 'max_execution_time', CAST(@@SESSION.max_execution_time AS CHAR)
UNION ALL SELECT 'innodb_lock_wait_timeout', CAST(@@SESSION.innodb_lock_wait_timeout AS CHAR)
UNION ALL SELECT 'autocommit', CAST(@@SESSION.autocommit AS CHAR)
UNION ALL SELECT 'cte_max_recursion_depth', CAST(@@SESSION.cte_max_recursion_depth AS CHAR)
UNION ALL SELECT 'innodb_rollback_on_timeout', CAST(@@GLOBAL.innodb_rollback_on_timeout AS CHAR)
UNION ALL SELECT 'innodb_autoinc_lock_mode', CAST(@@GLOBAL.innodb_autoinc_lock_mode AS CHAR)"

s0_report() {
  "$@" -N -B -e "$S0_QUERY"
}

# _s0_get NAME: the value of NAME in $_s0_out; fails unless NAME occurs exactly once.
_s0_get() {
  printf '%s\n' "$_s0_out" | awk -F '\t' -v n="$1" '$1 == n { v = $2; c++ } END { if (c != 1) exit 1; print v }'
}

s0_assert() {
  if ! _s0_out=$(s0_report "$@"); then
    echo "S0 ERROR: query failed: $*"
    return 2
  fi
  printf '%s\n' "$_s0_out"
  _s0_bad=0
  if _s0_v=$(_s0_get version) && printf '%s\n' "$_s0_v" | grep -qx '8\.0\.46'; then
    echo "S0 ok version=$_s0_v"
  else
    echo "S0 MISMATCH version: expected 8.0.46, got ${_s0_v:-<missing>}"; _s0_bad=1
  fi
  _s0_n=0
  while read -r _s0_name _s0_want; do
    [ -n "$_s0_name" ] || continue
    _s0_n=$((_s0_n + 1))
    if ! _s0_got=$(_s0_get "$_s0_name"); then
      echo "S0 MISMATCH $_s0_name: expected $_s0_want, got <missing or repeated>"; _s0_bad=1
    elif [ "$_s0_got" = "$_s0_want" ]; then
      echo "S0 ok $_s0_name=$_s0_got"
    else
      echo "S0 MISMATCH $_s0_name: expected $_s0_want, got $_s0_got"; _s0_bad=1
    fi
  done <<S0EOF
$S0_EXPECTED
S0EOF
  # The query returns exactly the expected variables plus version, no more.
  _s0_rows=$(printf '%s\n' "$_s0_out" | awk 'NF' | wc -l | tr -d ' ')
  if [ "$_s0_n" -ne 15 ] || [ "$_s0_rows" -ne $((_s0_n + 1)) ]; then
    echo "S0 MISMATCH row count: expected 15 variables + version, got $_s0_n expected and $_s0_rows rows"; _s0_bad=1
  fi
  if [ "$_s0_bad" -eq 0 ]; then echo "S0 PASS: $*"; return 0; fi
  echo "S0 FAIL: $*"
  return 1
}
