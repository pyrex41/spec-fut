# Fast ephemeral database sandboxes: temp data dir, Unix socket only (no TCP), durability off.
# Never use these settings in production.
#
# Source this file, then call:
#   pg_sandbox_start [dir]     exports PGDATA PGHOST PGPORT PGDATABASE PGUSER
#   mysql_sandbox_start [dir]  exports MYSQL_HOME MYSQL_UNIX_PORT MYSQL_SANDBOX
#   db_sandbox_stop            stops both and removes their dirs
# Default dir: the build dir inside `nix build` (destroyed with the build), otherwise mktemp under /tmp.
# `nix develop` also sets NIX_BUILD_TOP, so build mode is NIX_BUILD_TOP set and IN_NIX_SHELL unset.
# The path is short because Unix socket paths are limited to about 104 bytes on macOS.
#
# Pre-initialized data dirs (G2-02). The flake builds each data dir once, as a derivation that
# sources this file and calls `mysql_datadir_build $out` / `pg_datadir_build $out`, and passes the
# store path in SPEC_FUT_MYSQL_DATADIR / SPEC_FUT_PG_DATADIR. Such a $out holds:
#   data/           the initialized data dir (no TLS keys, no server UUID: the server makes fresh ones)
#   SHA256SUMS      the manifest of data/ (every dir and file, sha256 per file), recorded at build time
#   server-version  `mysqld --version` / `postgres --version` of the server that built it
# The start functions copy data/ into the sandbox and, before starting the server, check that the
# running server's --version equals server-version and that the copy's manifest equals SHA256SUMS.
# Any mismatch fails the start: a stale or altered data dir is never run. With the variable unset,
# the start functions initialize a fresh data dir as before.

_db_in_build() { [ -n "${NIX_BUILD_TOP:-}" ] && [ -z "${IN_NIX_SHELL:-}" ]; }

_db_sandbox_dir() {
  if [ -n "${1:-}" ]; then mkdir -p "$1" && printf '%s\n' "$1"
  elif _db_in_build; then mkdir -p "$NIX_BUILD_TOP/$2" && printf '%s\n' "$NIX_BUILD_TOP/$2"
  else mktemp -d "/tmp/$2-XXXXXX"; fi
}

_db_sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi
}

# Manifest of data dir $1: one line per dir ("dir  ./path") and per file ("<sha256>  ./path"),
# byte-sorted. Symlinks and other types are listed by type, so they cannot slip in unhashed.
_db_manifest() (
  cd "$1" || exit 1
  find . | LC_ALL=C sort | while IFS= read -r f; do
    if [ -L "$f" ]; then printf 'link  %s\n' "$f"
    elif [ -d "$f" ]; then printf 'dir  %s\n' "$f"
    elif [ -f "$f" ]; then _db_sha256 "$f" || exit 1
    else printf 'other  %s\n' "$f"; fi
  done
)

# Record the manifest and server version of the data dir built in $1/data.
_db_datadir_seal() {
  _db_manifest "$1/data" > "$1/SHA256SUMS" || return 1
  printf '%s\n' "$2" > "$1/server-version"
}

# Copy the pre-initialized data dir $1 (a build output, see the header) into the empty dir $2 and
# verify it. $3 is the running server's --version line.
_db_use_cached() {
  for _f in data SHA256SUMS server-version; do
    [ -e "$1/$_f" ] || { echo "db-sandbox: cached datadir $1 has no $_f" >&2; return 1; }
  done
  _built=$(cat "$1/server-version")
  [ "$_built" = "$3" ] || {
    echo "db-sandbox: STALE cached datadir $1: built by '$_built', running '$3'" >&2; return 1; }
  [ -d "$2" ] && [ -z "$(ls -A "$2")" ] || { echo "db-sandbox: $2 is not an empty dir" >&2; return 1; }
  cp -R "$1/data/." "$2/" && chmod -R u+w "$2" || return 1
  _got=$(_db_manifest "$2") || return 1
  [ "$_got" = "$(cat "$1/SHA256SUMS")" ] || {
    echo "db-sandbox: cached datadir hash MISMATCH: the copy of $1/data does not match $1/SHA256SUMS" >&2
    return 1; }
  echo "db-sandbox: cached datadir $1 verified ($(printf '%s\n' "$_got" | wc -l | tr -d ' ') entries)" >&2
}

# The bootstrap superuser is the fixed role $_PG_SUPERUSER, not the OS user running initdb. A cached
# data dir is built by whichever build user nix assigns (_nixbldN) and run by another, so a role
# named after the OS user would not exist at run time. Clients get the same role through PGUSER.
_PG_SUPERUSER=postgres
_pg_initdb() {
  LC_ALL=C initdb -D "$1" -U "$_PG_SUPERUSER" --auth=trust --no-locale --encoding=UTF8 >/dev/null
}

# Build a pre-initialized Postgres data dir into $1 (a derivation's $out).
pg_datadir_build() {
  mkdir -p "$1" && _pg_initdb "$1/data" || return 1
  _db_datadir_seal "$1" "$(postgres --version)"
}

pg_sandbox_start() {
  PGDATA=$(_db_sandbox_dir "${1:-}" pg) || return 1
  export PGDATA PGHOST="$PGDATA" PGPORT=5432 PGDATABASE=postgres PGUSER="$_PG_SUPERUSER"
  if [ -n "${SPEC_FUT_PG_DATADIR:-}" ]; then
    _db_use_cached "$SPEC_FUT_PG_DATADIR" "$PGDATA" "$(postgres --version)" || return 1
    chmod 700 "$PGDATA" || return 1
  else
    _pg_initdb "$PGDATA" || return 1
  fi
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

# Write my.cnf for a sandbox rooted at $1 (data dir $1/data). The same file is used to initialize
# a pre-initialized data dir and to run a copy of it, so on-disk settings always agree.
_mysql_write_cnf() {
  mkdir -p "$1/data" "$1/tmp" || return 1
  # my.cnf in MYSQL_HOME is read by both server and clients, so plain `mysql` connects over the socket.
  cat > "$1/my.cnf" <<CONF
[client]
socket = $1/mysql.sock
user = root
[mysqld]
datadir = $1/data
socket = $1/mysql.sock
pid-file = $1/mysqld.pid
log-error = $1/mysqld.log
tmpdir = $1/tmp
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
}

_mysql_initialize() {
  mysqld --defaults-file="$1/my.cnf" --initialize-insecure --user="$(id -un)" >/dev/null 2>&1 \
    || { cat "$1/mysqld.log" >&2; return 1; }
}

# Build a pre-initialized MySQL data dir into $1 (a derivation's $out).
mysql_datadir_build() {
  _b=$(_db_sandbox_dir "" myinit) || return 1
  _mysql_write_cnf "$_b" && _mysql_initialize "$_b" || return 1
  # TLS keys and the server UUID stay out of the store; the server generates them in each copy.
  rm -f "$_b"/data/*.pem "$_b/data/auto.cnf"
  mkdir -p "$1" && mv "$_b/data" "$1/data" || return 1
  _db_datadir_seal "$1" "$(mysqld --version)"
}

mysql_sandbox_start() {
  MYSQL_SANDBOX=$(_db_sandbox_dir "${1:-}" my) || return 1
  export MYSQL_SANDBOX MYSQL_HOME="$MYSQL_SANDBOX" MYSQL_UNIX_PORT="$MYSQL_SANDBOX/mysql.sock"
  _mysql_write_cnf "$MYSQL_SANDBOX" || return 1
  if [ -n "${SPEC_FUT_MYSQL_DATADIR:-}" ]; then
    _db_use_cached "$SPEC_FUT_MYSQL_DATADIR" "$MYSQL_SANDBOX/data" "$(mysqld --version)" || return 1
  else
    _mysql_initialize "$MYSQL_SANDBOX" || return 1
  fi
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
