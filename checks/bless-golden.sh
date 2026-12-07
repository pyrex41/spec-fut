#!/bin/sh
# Re-bless the golden pins in checks/golden/ (G1-03). Developer action only; no
# flake check calls this script.
#
#   sh checks/bless-golden.sh --bless --semver N --dst-log FILE
#
# Refuses (and writes nothing) unless both --bless and --semver N are given, N is
# a positive integer greater than the current SEMANTICS_VERSION, and FILE holds
# exactly one distinct DST "DIGEST ..." line (taken from a check-owner dst log).
#
# It runs the compiler and oracle for specs/ledger.json and specs/ledger-v2.json
# with the racket on PATH (use the flake devShell: nix develop .#kir) and writes:
#   ledger-v1.sha256  oracle-input, oracle-expected, oracle.terms (v1 spec)
#   ledger-v2.sha256  the same files from a second oracle run on the v2 spec
#   (emit-old.sha256, the old pipeline's emitted kernel.c, account_capacity.h
#   and Erlang, was retired at G1-12 and is no longer written: re-blessing it
#   from the residual backend would pin new output under the old-pipeline label.)
#   dst.digest        the DIGEST line from FILE
#   SEMANTICS_VERSION N
# The racket path is recorded as "# env racket=..." so a later mismatch can be
# reported as environment drift rather than silently re-blessed.
set -eu

die() { echo "bless-golden: refused: $*" >&2; exit 2; }

bless=0 semver="" dstlog=""
while [ $# -gt 0 ]; do
  case "$1" in
    --bless) bless=1; shift;;
    --semver) [ $# -ge 2 ] || die "--semver needs a value"; semver=$2; shift 2;;
    --dst-log) [ $# -ge 2 ] || die "--dst-log needs a value"; dstlog=$2; shift 2;;
    *) die "unknown argument '$1'";;
  esac
done
[ "$bless" -eq 1 ] || die "--bless is required"
[ -n "$semver" ] || die "--semver N is required"
case "$semver" in *[!0-9]*) die "--semver must be a positive integer, got '$semver'";; esac
[ "$semver" -gt 0 ] || die "--semver must be a positive integer, got '$semver'"
[ -n "$dstlog" ] || die "--dst-log FILE is required"
[ -f "$dstlog" ] || die "no such DST log: $dstlog"

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
gold="$root/checks/golden"
current=0
if [ -f "$gold/SEMANTICS_VERSION" ]; then
  current=$(cat "$gold/SEMANTICS_VERSION")
  case "$current" in ''|*[!0-9]*) die "existing SEMANTICS_VERSION is malformed";; esac
fi
[ "$semver" -gt "$current" ] || die "--semver $semver must exceed the current SEMANTICS_VERSION $current"

digest=$(grep -Eo 'DIGEST fnv1a64 [0-9a-f]{16} seed [0-9]+ runs [0-9]+ shadow_disagreements [0-9]+' "$dstlog" | sort -u)
[ -n "$digest" ] || die "no DIGEST line in $dstlog"
[ "$(printf '%s\n' "$digest" | wc -l | tr -d ' ')" -eq 1 ] || die "more than one distinct DIGEST line in $dstlog"

racket=$(command -v racket) || die "racket is not on PATH (use nix develop .#kir)"

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PLTUSERHOME="$tmp/racket-user"
out="$tmp/out" stage="$tmp/stage"
mkdir -p "$out/v2" "$out/v2-oracle" "$stage"
cd "$root"
# The compiles are kept so that a spec the compiler rejects cannot be blessed.
racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$out" specs/ledger-policy.rkt
racket compiler/compiler.rkt --module ledger_ref_v2 specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt
racket checks/oracle.rkt specs/ledger.json "$out"
racket checks/oracle.rkt specs/ledger-v2.json "$out/v2-oracle"

manifest() { # manifest <file> <description> <dir> <relpath>...
  f=$1 desc=$2 dir=$3; shift 3
  {
    echo "# $desc"
    echo "# blessed by checks/bless-golden.sh, SEMANTICS_VERSION $semver"
    echo "# env racket=$racket"
    for rel in "$@"; do
      [ -f "$dir/$rel" ] || die "capture did not produce $rel"
      echo "$(sha256 "$dir/$rel")  $rel"
    done
  } > "$stage/$f"
}
manifest ledger-v1.sha256 "oracle corpus (seed 42) for specs/ledger.json" "$out" \
  oracle-input oracle-expected oracle.terms
manifest ledger-v2.sha256 "oracle corpus (seed 42) for specs/ledger-v2.json" "$out/v2-oracle" \
  oracle-input oracle-expected oracle.terms
{
  echo "# DST reply digest (checks/check-dst.sh), SEMANTICS_VERSION $semver"
  echo "# source log sha256 $(sha256 "$dstlog")"
  echo "$digest"
} > "$stage/dst.digest"
echo "$semver" > "$stage/SEMANTICS_VERSION"

mkdir -p "$gold"
for f in ledger-v1.sha256 ledger-v2.sha256 dst.digest SEMANTICS_VERSION; do
  mv "$stage/$f" "$gold/$f"
done
echo "blessed checks/golden at SEMANTICS_VERSION $semver (racket $racket)"
