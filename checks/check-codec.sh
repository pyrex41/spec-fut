#!/bin/sh
# The `codec` check (G2-30a; G2-DESIGN §1.3, §1.7, §2.2, §3.4, §4.1; Critic C9, C13).
# compiler/codec-ref.rkt is class `checked`: this script is its differential, and the
# mutants below must be killed by it.
#
#   1. unit tests: raco test compiler/codec-ref.rkt
#   2. php leg: the pinned PHP 8.2 (nixos-25.11 php82; prod is PHP 8.2.29) runs
#      checks/codec/php-ref.php over checks/codec/php-corpus.tsv. Its output must be
#      byte-identical to the recorded checks/codec/php-fixtures.tsv, and every fixture
#      line byte-equal with the codec (checks/codec-diff.rkt php).
#   3. attrs leg (codec-attrs): MySQL 8.0.46 under S0 (s0_assert first; every client
#      call is a fresh mysql_s0 session). Each string of checks/codec/text-corpus.tsv
#      is stored in a utf8mb4 LONGTEXT and copied to a utf8mb3 LONGTEXT (strict 1366
#      refuses a non-BMP copy). CHAR_LENGTH, LENGTH, the trailing-space probe
#      CHAR_LENGTH(s) - CHAR_LENGTH(TRIM(TRAILING ' ' FROM s)) and the max-code-point
#      probe MAX(code point of SUBSTRING(s, n, 1) as utf32) must equal the codec's
#      char_len, byte_len, trail_sp and max_cp, per string and charset, and the codec's
#      utf8mb3 bad_string must coincide with MySQL's 1366.
#   3b. key leg (codec-key, G2-30b; Critic C8): per collation of checks/codec/key-corpus.tsv,
#      the `key` strings are stored in a VARCHAR column of that collation (charset to
#      match); for every pair, MySQL `a.s = b.s` must equal codec text-key equality (one
#      interner per collation); every `refuse:<code>` string must fail in the codec with
#      <code>. One key function: codec-ref.rkt must take its key from q-coll (coll-key)
#      and must not compute weights, case folds or tables itself (grep below).
#   4. mutants, each applied to a scratch copy and run against the recorded PHP
#      fixtures and the MySQL rows from step 3 (MySQL's output does not depend on the
#      codec): QM-46 (byte counted as char), QM-47 (trail_sp off by one), VT17-F2
#      (F2_iso_zulu emits +00:00 for Z), QM-22 (q-coll's unicode_ci `ascii` key skips
#      rtrim_sp, so the codec key does). Each is killed only by a MISMATCH line from
#      its required catcher (attrs for QM-46/QM-47, php for VT17-F2, key for QM-22): "KILLED"; one
#      that is not prints "NOT KILLED" and fails the check.
set -eu
: "${SPEC_FUT_MYSQL_DATADIR:?codec check needs the pre-initialized MySQL data dir}"
work=${TMPDIR:-/tmp}/codec-check
rm -rf "$work"; mkdir -p "$work"

raco test compiler/codec-ref.rkt

php -v | head -1
php -r 'exit(PHP_MAJOR_VERSION === 8 && PHP_MINOR_VERSION === 2 ? 0 : 1);' ||
  { echo "FAIL codec: the php leg needs PHP 8.2" >&2; exit 1; }
php checks/codec/php-ref.php < checks/codec/php-corpus.tsv > "$work/php.tsv"
cmp checks/codec/php-fixtures.tsv "$work/php.tsv" ||
  { echo "FAIL codec: PHP output differs from the recorded checks/codec/php-fixtures.tsv" >&2; exit 1; }
racket checks/codec-diff.rkt php checks/codec/php-fixtures.tsv checks/codec/php-corpus.tsv

. nix/db-sandbox.sh
trap db_sandbox_stop EXIT
mysql_sandbox_start
. checks/lib-s0.sh
s0_assert mysql_s0 > "$work/s0.txt" || { cat "$work/s0.txt"; echo "FAIL codec: S0" >&2; exit 1; }
tail -1 "$work/s0.txt"
corpus=checks/codec/text-corpus.tsv
racket checks/codec-diff.rkt attrs-sql "$corpus" > "$work/load.sql"
mysql_s0 < "$work/load.sql"
racket checks/codec-diff.rkt attrs-update-sql "$corpus" > "$work/update.sql"
# --force keeps going past each refused copy; its exit status is non-zero then.
mysql_s0 --force < "$work/update.sql" 2> "$work/update.err" || true
grep -v '^ERROR 1366 ' "$work/update.err" | grep . &&
  { echo "FAIL codec: unexpected MySQL output on the utf8mb3 copy" >&2; exit 1; }
racket checks/codec-diff.rkt attrs-query-sql > "$work/query.sql"
mysql_s0 -N -B < "$work/query.sql" > "$work/rows.tsv"
racket checks/codec-diff.rkt attrs "$corpus" "$work/rows.tsv" "$work/update.err"

grep -q '"q-coll.rkt"' compiler/codec-ref.rkt && grep -q '(coll-key (coll-name c) s)' compiler/codec-ref.rkt ||
  { echo "FAIL codec: text-key does not take its key from q-coll" >&2; exit 1; }
if grep -nE 'coll-key/table|coll-char-weight|char-weight|coll-table|char-foldcase|string-foldcase|char-downcase|\.tbl|WEIGHT_STRING' compiler/codec-ref.rkt; then
  echo "FAIL codec: a second key function in codec-ref.rkt (Critic C8)" >&2; exit 1
fi
kcorpus=checks/codec/key-corpus.tsv
racket checks/codec-diff.rkt key-sql "$kcorpus" > "$work/key.sql"
mysql_s0 -N -B < "$work/key.sql" > "$work/keyrows.tsv"
racket checks/codec-diff.rkt key "$kcorpus" "$work/keyrows.tsv"

killed=0
for m in QM-46 QM-47 VT17-F2 QM-22; do
  # The leg that must catch it (the patch header's "Required catcher"); a crash or a compile
  # error is not a kill: the catcher's log must hold a MISMATCH line.
  case $m in VT17-F2) leg=php ;; QM-22) leg=key ;; *) leg=attrs ;; esac
  t="$work/mutant-$m"
  mkdir -p "$t"
  cp -R compiler checks "$t/"
  chmod -R u+w "$t"
  rm -rf "$t/compiler/compiled" "$t/checks/compiled"
  (cd "$t" && patch -s -p1 < "checks/mutants/$m.patch") ||
    { echo "FAIL codec: mutant $m does not apply" >&2; exit 1; }
  if [ "$leg" = php ]; then
    (cd "$t" && racket checks/codec-diff.rkt php checks/codec/php-fixtures.tsv) > "$work/$m.log" 2>&1 || true
  elif [ "$leg" = key ]; then
    (cd "$t" && racket checks/codec-diff.rkt key "$kcorpus" "$work/keyrows.tsv") > "$work/$m.log" 2>&1 || true
  else
    (cd "$t" && racket checks/codec-diff.rkt attrs "$corpus" "$work/rows.tsv" "$work/update.err") > "$work/$m.log" 2>&1 || true
  fi
  if grep -q '^MISMATCH' "$work/$m.log"; then
    echo "KILLED $m ($leg leg, $(grep -c '^MISMATCH' "$work/$m.log") mismatches): $(grep -m1 '^MISMATCH' "$work/$m.log")"
    killed=$((killed + 1))
  else
    echo "NOT KILLED $m ($leg leg)"; tail -3 "$work/$m.log"
  fi
done
test "$killed" -eq 4 || { echo "FAIL codec: a mutant was not killed" >&2; exit 1; }
echo "codec: PASS"
