# Fast ephemeral database sandboxes: temp data dir, Unix socket only (no TCP), durability off.
# Never use these settings in production.
#
# Source this file, then call:
#   pg_sandbox_start [dir]     exports PGDATA PGHOST PGPORT PGDATABASE
#   mysql_sandbox_start [dir]  exports MYSQL_HOME MYSQL_UNIX_PORT MYSQL_SANDBOX
#   db_sandbox_stop            stops both and removes their dirs
# Default dir: the build dir inside `nix build` (destroyed with the build), otherwise mktemp under /tmp.
# `nix develop` also sets NIX_BUILD_TOP, so build mode is NIX_BUILD_TOP set and IN_NIX_SHELL unset.
# The path is short because Unix socket paths are limited to about 104 bytes on macOS.

_db_in_build() { [ -n "${NIX_BUILD_TOP:-}" ] && [ -z "${IN_NIX_SHELL:-}" ]; }

_db_sandbox_dir() {
  if [ -n "${1:-}" ]; then mkdir -p "$1" && printf '%s\n' "$1"
  elif _db_in_build; then mkdir -p "$NIX_BUILD_TOP/$2" && printf '%s\n' "$NIX_BUILD_TOP/$2"
  else mktemp -d "/tmp/$2-XXXXXX"; fi
}

pg_sandbox_start() {
  PGDATA=$(_db_sandbox_dir "${1:-}" pg) || return 1
  export PGDATA PGHOST="$PGDATA" PGPORT=5432 PGDATABASE=postgres
  LC_ALL=C initdb -D "$PGDATA" --auth=trust --no-locale --encoding=UTF8 >/dev/null || return 1
  cat >> "$PGDATA/postgresql.conf" <<CONF
listen_addresses = ''
unix_socket_directories = '$PGDATA'
fsync = off
synchronous_commit = off
full_page_writes = off
shared_buffers = 128MB
dynamic_shared_memory_type = mmap
CONF
  pg_ctl -D "$PGDATA" -l "$PGDATA/postgres.log" -w start >/dev/null \
    || { cat "$PGDATA/postgres.log" >&2; return 1; }
}

mysql_sandbox_start() {
  MYSQL_SANDBOX=$(_db_sandbox_dir "${1:-}" my) || return 1
  export MYSQL_SANDBOX MYSQL_HOME="$MYSQL_SANDBOX" MYSQL_UNIX_PORT="$MYSQL_SANDBOX/mysql.sock"
  mkdir -p "$MYSQL_SANDBOX/data" "$MYSQL_SANDBOX/tmp"
  # my.cnf in MYSQL_HOME is read by both server and clients, so plain `mysql` connects over the socket.
  cat > "$MYSQL_SANDBOX/my.cnf" <<CONF
[client]
socket = $MYSQL_UNIX_PORT
user = root
[mysqld]
datadir = $MYSQL_SANDBOX/data
socket = $MYSQL_UNIX_PORT
pid-file = $MYSQL_SANDBOX/mysqld.pid
log-error = $MYSQL_SANDBOX/mysqld.log
tmpdir = $MYSQL_SANDBOX/tmp
skip-networking
mysqlx = OFF
skip-log-bin
innodb_flush_log_at_trx_commit = 0
innodb_doublewrite = OFF
innodb_flush_method = nosync
sync_binlog = 0
innodb_buffer_pool_size = 128M
innodb_log_file_size = 48M
innodb_redo_log_capacity = 64M
# 8.4 refuses FKs onto non-unique keys (ER 6125); FG's schema has them and Aurora 8.0 accepts them.
# loose- so 8.0 (which lacks the variable) ignores it.
loose-restrict_fk_on_non_standard_key = OFF
character-set-server = utf8mb4
collation-server = utf8mb4_0900_ai_ci
CONF
  mysqld --defaults-file="$MYSQL_SANDBOX/my.cnf" --initialize-insecure --user="$(id -un)" >/dev/null 2>&1 \
    || { cat "$MYSQL_SANDBOX/mysqld.log" >&2; return 1; }
  mysqld --defaults-file="$MYSQL_SANDBOX/my.cnf" --user="$(id -un)" >/dev/null 2>&1 &
  i=0
  until mysqladmin --defaults-file="$MYSQL_SANDBOX/my.cnf" ping >/dev/null 2>&1; do
    i=$((i + 1)); [ "$i" -gt 300 ] && { cat "$MYSQL_SANDBOX/mysqld.log" >&2; return 1; }
    sleep 0.1
  done
}

db_sandbox_stop() {
  if [ -n "${PGDATA:-}" ] && [ -d "$PGDATA" ]; then
    pg_ctl -D "$PGDATA" -m immediate stop >/dev/null 2>&1 || true
    _db_in_build || rm -rf "$PGDATA"
  fi
  if [ -n "${MYSQL_SANDBOX:-}" ] && [ -d "$MYSQL_SANDBOX" ]; then
    mysqladmin --defaults-file="$MYSQL_SANDBOX/my.cnf" shutdown >/dev/null 2>&1 \
      || { [ -f "$MYSQL_SANDBOX/mysqld.pid" ] && kill "$(cat "$MYSQL_SANDBOX/mysqld.pid")" 2>/dev/null; } || true
    _db_in_build || rm -rf "$MYSQL_SANDBOX"
  fi
  return 0
}

# Stop both sandboxes when process $1 exits. A shell EXIT trap is not enough: `nix develop -c`
# execs the command, so the trap is lost.
db_sandbox_reap_on_exit() {
  _owner=$1
  ( trap '' HUP INT
    while kill -0 "$_owner" 2>/dev/null; do sleep 1; done
    db_sandbox_stop ) >/dev/null 2>&1 </dev/null &
}

# Reference session S0 (G2-DESIGN §3.1, plus G2-DAG G2-01 / Critic C2, C3, C4).
# S0 is set per session by the client's --init-command (rerun on reconnect), never as a server
# default: the server keeps its own defaults (utf8mb4_0900_ai_ci, ONLY_FULL_GROUP_BY, SYSTEM tz),
# which checks/check-db-sandbox.sh asserts. One SET statement, so a C runner can reuse the text.
# collation_connection comes last: setting character_set_connection resets it.
# max_execution_time, innodb_lock_wait_timeout and cte_max_recursion_depth are pinned to the
# sandbox defaults; their prod values are [OPEN]. innodb_rollback_on_timeout (OFF) and
# innodb_autoinc_lock_mode (2) are server-only (not settable per session), so S0 does not set
# them; checks/lib-s0.sh asserts them. checks/lib-s0.sh holds the expected values, kept apart
# from this text on purpose.
MYSQL_S0_SET="SET @@SESSION.character_set_client = 'utf8mb3', @@SESSION.character_set_connection = 'utf8mb3', @@SESSION.character_set_results = 'utf8mb3', @@SESSION.collation_connection = 'utf8mb3_general_ci', @@SESSION.sql_mode = 'STRICT_TRANS_TABLES,NO_ZERO_IN_DATE,NO_ZERO_DATE,ERROR_FOR_DIVISION_BY_ZERO,NO_ENGINE_SUBSTITUTION', @@SESSION.time_zone = '+00:00', @@SESSION.group_concat_max_len = 1024, @@SESSION.div_precision_increment = 4, @@SESSION.transaction_isolation = 'REPEATABLE-READ', @@SESSION.max_execution_time = 0, @@SESSION.innodb_lock_wait_timeout = 50, @@SESSION.autocommit = 1, @@SESSION.cte_max_recursion_depth = 1000"

# mysql_s0 [mysql args...]: the sandbox `mysql` client with S0 set on its session.
mysql_s0() { mysql --init-command="$MYSQL_S0_SET" "$@"; }
