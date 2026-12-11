#!/bin/sh
# coll-axioms (G2-22a; G2-DAG row G2-22a, G2-DESIGN §3.3 and §6.3 item 8, Critic C8 and C20).
# Run from the source root (the flake check does `cd <source>`); the source tree is never written.
#
#  1. raco test compiler/q-coll.rkt (q-coll's unit tests; `query` runs them too).
#  2. Axioms: racket checks/coll-axioms.rkt over the pinned tables compiler/collation/*.tbl
#     (trusted, total over every table entry; see its header).
#  3. Pin: the tables' sha256 lines equal checks/golden/collation.sha256 exactly (same files, same
#     hashes; a missing or extra table fails).
#  4. Re-extraction: start the MySQL sandbox (pre-initialized data dir, SPEC_FUT_MYSQL_DATADIR),
#     run checks/extract-collation.sh into a temp dir under S0, and byte-compare every table
#     with the pinned one (cmp) and with the pin's hash. Any drift between the server and the
#     pinned tables turns this red.
#  5. QM-45 (must fail): apply checks/mutants/QM-45.patch (one general_ci weight perturbed) to a
#     scratch copy of compiler/q-coll.rkt, compiler/collation/ and checks/coll-axioms.rkt, with
#     `patch -p1 -F0 -N` (no fuzz), and run the axiom check there, without the hash compare. It
#     must exit 1 and print "FAIL utf8mb3_general_ci pad-unique". The no-op canary
#     checks/mutants/collnoop.patch (a comment-only change) must leave it at exit 0.
# The pin is never re-blessed by a check: this script only reads checks/golden/collation.sha256.
set -eu
: "${SPEC_FUT_MYSQL_DATADIR:?coll-axioms needs the pre-initialized MySQL data dir}"
pin=checks/golden/collation.sha256
src=$(pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
# hashes DIR: "<sha256>  <name>.tbl" per table, byte-sorted by name (the pin's format).
hashes() { for f in $(cd "$1" && ls *.tbl | LC_ALL=C sort); do echo "$(sha "$1/$f")  $f"; done; }

# 1. unit tests
raco test compiler/q-coll.rkt

# 2. axioms over the pinned tables
racket checks/coll-axioms.rkt

# 3. pin
test -f "$pin" || { echo "FAIL coll-axioms: $pin missing" >&2; exit 1; }
hashes compiler/collation > "$w/pinned.sha256"
if ! cmp -s "$w/pinned.sha256" "$pin"; then
  diff "$pin" "$w/pinned.sha256" >&2 || true
  echo "FAIL coll-axioms: compiler/collation/*.tbl differ from $pin" >&2; exit 1
fi
echo "PASS coll-axioms pin: $(wc -l < "$pin" | tr -d ' ') tables equal $pin"

# 4. re-extraction from the sandbox server under S0
. nix/db-sandbox.sh
trap 'db_sandbox_stop; rm -rf "$w"' EXIT
mysql_sandbox_start
sh checks/extract-collation.sh "$w/extract"
for f in $(cd compiler/collation && ls *.tbl); do
  cmp "compiler/collation/$f" "$w/extract/$f" ||
    { echo "FAIL coll-axioms re-extraction: $f differs from the server" >&2; exit 1; }
done
hashes "$w/extract" > "$w/extract.sha256"
cmp "$w/extract.sha256" "$pin" ||
  { echo "FAIL coll-axioms re-extraction: the re-extracted set differs from $pin" >&2; exit 1; }
echo "PASS coll-axioms re-extraction: $(wc -l < "$pin" | tr -d ' ') tables byte-equal the pin ($(mysql -N -B -e 'SELECT VERSION()'))"

# 5. QM-45 and its no-op canary, each in its own scratch copy
mutant() { # ID -> runs the axiom check on a patched scratch copy; prints its rc
  t="$w/$1"
  mkdir -p "$t/compiler" "$t/checks"
  cp compiler/q-coll.rkt "$t/compiler/"
  cp -R compiler/collation "$t/compiler/collation"
  cp checks/coll-axioms.rkt "$t/checks/"
  chmod -R u+w "$t" # the sources are read-only store copies inside the check
  before=$(cd "$t" && find . -type f | LC_ALL=C sort | while read -r f; do echo "$(sha "$f") $f"; done)
  (cd "$t" && patch -p1 -F0 -N -s < "$src/checks/mutants/$1.patch") ||
    { echo "FAIL coll-axioms: $1.patch does not apply exactly" >&2; exit 1; }
  after=$(cd "$t" && find . -type f | LC_ALL=C sort | while read -r f; do echo "$(sha "$f") $f"; done)
  changed=$(printf '%s\n%s\n' "$before" "$after" | LC_ALL=C sort | uniq -u | awk '{print $2}' | LC_ALL=C sort -u)
  [ "$(printf '%s\n' "$changed" | awk 'NF' | wc -l | tr -d ' ')" -eq 1 ] ||
    { echo "FAIL coll-axioms: $1.patch must change exactly one file, changed: $changed" >&2; exit 1; }
  rc=0
  (cd "$t" && racket checks/coll-axioms.rkt) > "$t.out" 2>&1 || rc=$?
  echo "$rc"
}
rc=$(mutant QM-45)
grep '^FAIL' "$w/QM-45.out" | sed 's/^/  QM-45: /'
if [ "$rc" -eq 1 ] && grep -q '^FAIL utf8mb3_general_ci pad-unique: U+0009 has the pad weight 0020' "$w/QM-45.out"; then
  echo "PASS coll-axioms QM-45: KILLED by the axiom check (pad-unique), rc=1"
else
  cat "$w/QM-45.out" >&2
  echo "FAIL coll-axioms QM-45: NOT KILLED (rc=$rc)" >&2; exit 1
fi
rc=$(mutant collnoop)
if [ "$rc" -eq 0 ] && ! grep -q '^FAIL' "$w/collnoop.out"; then
  echo "PASS coll-axioms collnoop: NOT KILLED (rc=0), as a comment-only change must be"
else
  cat "$w/collnoop.out" >&2
  echo "FAIL coll-axioms collnoop: the canary was killed (rc=$rc)" >&2; exit 1
fi
echo "PASS coll-axioms: axioms, pin, re-extraction, QM-45 killed, canary not killed"
