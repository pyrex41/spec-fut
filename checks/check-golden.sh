#!/bin/sh
# Compare generated artifacts against the golden pins in checks/golden/ (G1-03).
#
#   sh checks/check-golden.sh files  <golden.sha256> <dir>
#       Every "<sha256>  <relpath>" line of the golden must match the sha256 of
#       <dir>/<relpath>. The golden lists the exact file set; nothing else in <dir>
#       is looked at.
#   sh checks/check-golden.sh digest <golden.digest> <dst-output>
#       The single DIGEST line of <dst-output> must equal the golden DIGEST line.
#
# Golden comment lines "# env NAME=PATH" record the tool path (e.g. racket) used
# at bless time. A path change with matching hashes only warns. A hash mismatch
# always fails; it is labelled "environment drift" when a recorded tool path
# differs, otherwise "semantic change". Never re-bless to make this pass:
# re-blessing needs checks/bless-golden.sh --bless --semver N.
#
# Fails closed: missing golden, empty golden, missing SEMANTICS_VERSION, missing
# artifact, or anything unparsable is a failure.
set -eu

die() { echo "GOLDEN FAIL: $*" >&2; exit 1; }

[ $# -eq 3 ] || die "usage: check-golden.sh files|digest <golden> <path>"
mode=$1 golden=$2 target=$3

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
semver_file="$here/golden/SEMANTICS_VERSION"
[ -f "$semver_file" ] || die "missing $semver_file"
semver=$(cat "$semver_file")
case "$semver" in ''|*[!0-9]*) die "SEMANTICS_VERSION is not a positive integer: '$semver'";; esac
[ -f "$golden" ] || die "missing golden $golden"

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# Environment drift: compare recorded tool paths with the current ones.
drift=""
envlines=$(grep -E '^# env [A-Za-z0-9_-]+=' "$golden" || true)
if [ -n "$envlines" ]; then
  while IFS= read -r line; do
    kv=${line#\# env }
    name=${kv%%=*} recorded=${kv#*=}
    current=$(command -v "$name" 2>/dev/null || echo "<not found>")
    if [ "$current" != "$recorded" ]; then
      drift="$drift $name"
      echo "GOLDEN WARN: $name path differs from bless time: recorded $recorded, current $current" >&2
    fi
  done <<EOF
$envlines
EOF
fi

mismatch() {
  if [ -n "$drift" ]; then
    die "$golden: $1 [ENVIRONMENT DRIFT:$drift changed since bless; not proven a semantic change, do not re-bless silently]"
  fi
  if [ -z "$envlines" ]; then
    die "$golden: $1 [toolchain not recorded in this golden: semantic change or toolchain drift]"
  fi
  die "$golden: $1 [SEMANTIC CHANGE: same toolchain, different output]"
}

case "$mode" in
  files)
    [ -d "$target" ] || die "missing directory $target"
    entries=$(grep -Ev '^(#|[[:space:]]*$)' "$golden" || true)
    [ -n "$entries" ] || die "$golden has no hash lines"
    bad=0 n=0
    while IFS= read -r line; do
      case "$line" in
        *'  '*) ;;
        *) die "$golden: unparsable line '$line'";;
      esac
      want=${line%%  *} rel=${line#*  }
      printf '%s' "$want" | grep -Eqx '[0-9a-f]{64}' || die "$golden: bad hash for $rel"
      [ -f "$target/$rel" ] || die "$golden: missing artifact $target/$rel"
      got=$(sha256 "$target/$rel")
      n=$((n + 1))
      if [ "$got" = "$want" ]; then
        echo "golden ok   $got  $rel"
      else
        echo "golden DIFF $got  $rel (golden $want)" >&2
        bad=$((bad + 1))
      fi
    done <<EOF
$entries
EOF
    [ "$bad" -eq 0 ] || mismatch "$bad of $n artifacts differ"
    echo "PASS golden $(basename "$golden"): $n artifacts, SEMANTICS_VERSION $semver"
    ;;
  digest)
    [ -f "$target" ] || die "missing DST output $target"
    want=$(grep -E '^DIGEST ' "$golden" || true)
    [ "$(printf '%s\n' "$want" | grep -c '^DIGEST ')" -eq 1 ] || die "$golden must hold exactly one DIGEST line"
    got=$(grep -E '^DIGEST ' "$target" || true)
    [ "$(printf '%s\n' "$got" | grep -c '^DIGEST ')" -eq 1 ] || die "$target must hold exactly one DIGEST line"
    if [ "$got" = "$want" ]; then
      echo "golden ok   $got"
    else
      echo "golden DIFF got:    $got" >&2
      echo "golden DIFF golden: $want" >&2
      mismatch "DST digest differs"
    fi
    echo "PASS golden $(basename "$golden"), SEMANTICS_VERSION $semver"
    ;;
  *) die "unknown mode '$mode'";;
esac
