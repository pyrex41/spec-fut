#!/bin/sh
# q-import differential, mutant and 0900 control (G2-19; G2-DAG row G2-19, Critic C9, C14, C20;
# G2-DESIGN §3.3). Runs inside checks.db-sandbox, after checks/check-db-sandbox.sh, from the source
# root; the source tree is never written to.
#
#   base     compiler/q-import.rkt imports the synthetic FG-shaped fixture
#            compiler/test-fixtures/q-import-schema.json (bound to its sha256) and
#            checks/q-import-diff.rkt finds every column fact equal to information_schema.COLUMNS
#            of the fixture's source DDL in the sandbox MySQL 8.0.46 (PASS line, exit 0);
#   QI-1     checks/mutants/QI-1.patch (one nullable flag flipped in q-import.rkt) in a scratch
#            copy: the differential must go red (exit 1 with a MISMATCH on IS_NULLABLE): KILLED;
#   QI-0900  checks/mutants/QI-0900.patch (the DDL loaded into the 0900-default database without
#            its per-table charset/collation) in a scratch copy: the differential must go red
#            (exit 1, a MISMATCH naming utf8mb4_0900_ai_ci): KILLED.
# Each patch applies with `patch -p1 -F0 -N` (no fuzz) and must change exactly its one target file.
# A mutant or control that the differential does not catch fails the run (NOT KILLED, exit 1).
# The real v3 schema (fg-v3-spec inventory/schema.json, the 53 tables-touched tables) is not in this
# repository (lane rule, G2-DAG §0.8); its run is recorded in the G2-19 evidence with the same harness.
set -eu
: "${SPEC_FUT_MYSQL_DATADIR:?q-import check needs the pre-initialized MySQL data dir}"
. nix/db-sandbox.sh
W=$(mktemp -d "${TMPDIR:-/tmp}/q-import.XXXXXX")
MY=
trap 'db_sandbox_stop; rm -rf "$W"; case "$MY" in /tmp/qi-*) rm -rf "$MY";; esac' EXIT
# Its own sandbox dir: inside `nix build` checks/check-db-sandbox.sh has already used (and left)
# $NIX_BUILD_TOP/my, and a cached data dir is copied only into an empty dir. Short paths: the Unix
# socket path limit is about 104 bytes on macOS.
if [ -n "${NIX_BUILD_TOP:-}" ] && [ -z "${IN_NIX_SHELL:-}" ]; then MY="$NIX_BUILD_TOP/qi"; else MY=$(mktemp -d /tmp/qi-XXXXXX); fi
mysql_sandbox_start "$MY"

sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
SRC=$(pwd)
F=compiler/test-fixtures/q-import-schema.json
SHA=$(sha "$F")

racket checks/q-import-diff.rkt "$F" "$SHA" tenant > "$W/base.out" 2>&1 || {
  cat "$W/base.out"; echo "FAIL q-import: base differential is not green" >&2; exit 1; }
cat "$W/base.out"
grep -q '^q-import-diff: PASS 8 tables, 47 columns ' "$W/base.out" || {
  echo "FAIL q-import: base differential did not cover the 8 fixture tables / 47 columns" >&2; exit 1; }

kill_one() {  # ID TARGET SIGNATURE
  id=$1 target=$2 sig=$3
  T="$W/$id"
  mkdir -p "$T"
  cp -R compiler checks "$T/"
  chmod -R u+w "$T"
  before=$(cd "$T" && find compiler checks -type f -exec sh -c 'for f; do printf "%s %s\n" "$f" "$(cat "$f" | cksum)"; done' sh {} + | LC_ALL=C sort)
  (cd "$T" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$id.patch") || { echo "FAIL q-import: $id.patch does not apply" >&2; exit 1; }
  after=$(cd "$T" && find compiler checks -type f -exec sh -c 'for f; do printf "%s %s\n" "$f" "$(cat "$f" | cksum)"; done' sh {} + | LC_ALL=C sort)
  changed=$(printf '%s\n%s\n' "$before" "$after" | LC_ALL=C sort | uniq -u | cut -d' ' -f1 | LC_ALL=C sort -u)
  [ "$changed" = "$target" ] || { echo "FAIL q-import: $id changed '$changed', expected only $target" >&2; exit 1; }
  rc=0
  (cd "$T" && racket checks/q-import-diff.rkt "$F" "$SHA" tenant) > "$T/out" 2>&1 || rc=$?
  sed "s/^/  $id: /" "$T/out" | head -8
  if [ $rc -eq 1 ] && grep -q "^MISMATCH .*$sig" "$T/out"; then
    echo "q-import: KILLED $id"
  else
    echo "FAIL q-import: NOT KILLED $id (rc=$rc)" >&2; exit 1
  fi
}
kill_one QI-1 compiler/q-import.rkt '[.]status: information_schema'
kill_one QI-0900 checks/q-import-diff.rkt 'utf8mb4_0900_ai_ci'
echo "q-import: differential PASS, QI-1 and QI-0900 KILLED"
