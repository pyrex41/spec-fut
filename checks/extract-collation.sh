#!/bin/sh
# Extract the collation weight tables from the sandbox MySQL (G2-22a; G2-DESIGN §3.3, Critic C8, C20).
#
#   sh checks/extract-collation.sh OUTDIR
#
# Needs a running MySQL sandbox (nix/db-sandbox.sh mysql_sandbox_start; MYSQL_UNIX_PORT set).
# It opens fresh mysql_s0 sessions, asserts S0 (checks/lib-s0.sh, which also asserts 8.0.46)
# and writes one OUTDIR/<collation>.tbl per collation below:
#
#   utf8mb3_general_ci   U+0000..U+FFFF  PAD SPACE   (q-coll key table)
#   utf8mb3_bin          U+0000..U+FFFF  PAD SPACE   (q-coll key table)
#   utf8mb4_bin          U+0000..U+FFFF  PAD SPACE   (q-coll key table; BMP only)
#   latin1_swedish_ci    the 256 latin1 bytes, keyed by the code point MySQL decodes each to
#   utf8mb4_unicode_ci   U+0000..U+007F  PAD SPACE   (checks q-coll's `ascii` key only)
#   utf8mb4_0900_ai_ci   U+0000..U+007F  NO PAD      (checks q-coll's `ascii` key only)
#
# Each code point is built as its UTF-8 bytes (UNHEX), converted from binary to the charset with
# CONVERT ... USING (which validates: an invalid sequence such as a surrogate gives NULL), then
# COLLATE'd and passed to WEIGHT_STRING. A line is "<code point hex, 4 digits> <weight>", where
# <weight> is the HEX of WEIGHT_STRING, `invalid` when the conversion gives NULL (not a character
# of the charset) and `empty` when the weight string is empty (an ignorable character).
# The header also records the server's PAD_ATTRIBUTE for the collation (information_schema.COLLATIONS),
# which coll-axioms compares with q-coll's named PAD / NO PAD classes (Critic C20).
# Lines are in code point order. The output depends only on the server's collation data: no
# version, date or path is written, so a re-extraction on the same server is byte-identical.
# checks/golden/collation.sha256 pins the files; checks/check-coll-axioms.sh re-extracts and
# compares byte for byte, then checks the axioms (checks/coll-axioms.rkt).
set -eu
out=${1:?usage: extract-collation.sh OUTDIR}
: "${MYSQL_UNIX_PORT:?extract-collation needs a running MySQL sandbox}"
. nix/db-sandbox.sh
. checks/lib-s0.sh
s0_assert mysql_s0 > /dev/null || { s0_assert mysql_s0 >&2; echo "extract-collation: S0 assertion failed" >&2; exit 1; }
mkdir -p "$out"

# 16 hex digits; n = 0..65535 from four of them (no recursive CTE: S0 caps recursion at 1000).
digits="SELECT 0 v UNION ALL SELECT 1 UNION ALL SELECT 2 UNION ALL SELECT 3 UNION ALL SELECT 4 UNION ALL SELECT 5 UNION ALL SELECT 6 UNION ALL SELECT 7 UNION ALL SELECT 8 UNION ALL SELECT 9 UNION ALL SELECT 10 UNION ALL SELECT 11 UNION ALL SELECT 12 UNION ALL SELECT 13 UNION ALL SELECT 14 UNION ALL SELECT 15"
bmp="SELECT a.v*4096 + b.v*256 + c.v*16 + e.v AS n FROM ($digits) a, ($digits) b, ($digits) c, ($digits) e"
ascii="SELECT b.v*16 + e.v AS n FROM ($digits) b, ($digits) e WHERE b.v < 8"
# The UTF-8 bytes of code point n (n <= 0xFFFF), as hex.
utf8="CASE WHEN n < 128 THEN LPAD(HEX(n), 2, '0')
  WHEN n < 2048 THEN CONCAT(HEX(192 | (n >> 6)), HEX(128 | (n & 63)))
  ELSE CONCAT(HEX(224 | (n >> 12)), HEX(128 | ((n >> 6) & 63)), HEX(128 | (n & 63))) END"
weight() { # $1 = string expression
  echo "CASE WHEN $1 IS NULL THEN 'invalid' WHEN WEIGHT_STRING($1) = '' THEN 'empty' ELSE HEX(WEIGHT_STRING($1)) END"
}

# extract NAME HEADER-DOMAIN QUERY
extract() {
  f="$out/$1.tbl"
  {
    echo "# collation $1"
    echo "# pad_attribute $(mysql_s0 -N -B -e "SELECT PAD_ATTRIBUTE FROM information_schema.COLLATIONS WHERE COLLATION_NAME = '$1'")"
    echo "# domain $2"
    echo "# line: <code point> <HEX(WEIGHT_STRING)> | invalid | empty (checks/extract-collation.sh, under S0)"
    mysql_s0 -N -B -e "$3"
  } > "$f.tmp"
  mv "$f.tmp" "$f"
}

# unicode NAME CHARSET DOMAIN-QUERY DOMAIN-LABEL
unicode() {
  s="CONVERT(UNHEX($utf8) USING $2) COLLATE $1"
  extract "$1" "$4" "SELECT CONCAT(LPAD(HEX(n), 4, '0'), ' ', $(weight "$s")) FROM ($3) t ORDER BY n"
}

unicode utf8mb3_general_ci utf8mb3 "$bmp" "0000-FFFF"
unicode utf8mb3_bin utf8mb3 "$bmp" "0000-FFFF"
unicode utf8mb4_bin utf8mb4 "$bmp" "0000-FFFF"
unicode utf8mb4_unicode_ci utf8mb4 "$ascii" "0000-007F"
unicode utf8mb4_0900_ai_ci utf8mb4 "$ascii" "0000-007F"

# latin1: each byte x, keyed by the code point MySQL decodes it to (HEX of its utf32 form).
l1="CONVERT(UNHEX(LPAD(HEX(x), 2, '0')) USING latin1) COLLATE latin1_swedish_ci"
cp="CAST(CONV(HEX(CONVERT($l1 USING utf32)), 16, 10) AS UNSIGNED)"
extract latin1_swedish_ci "latin1 bytes 00-FF by decoded code point" \
  "SELECT CONCAT(LPAD(HEX(cp), 4, '0'), ' ', w) FROM (SELECT $cp AS cp, $(weight "$l1") AS w FROM (SELECT b.v*16 + e.v AS x FROM ($digits) b, ($digits) e) t) u ORDER BY cp"

for f in "$out"/*.tbl; do echo "extract-collation: $(basename "$f") $(grep -vc '^#' "$f") entries"; done
