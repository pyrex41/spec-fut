#!/bin/sh
# checks.g2s-thorn (G2S-00; G2S-DAG row G2S-00, G2S-R5). SUPPORTING toolchain check: no THORN
# result raises a status in G2.
#
#   SHEN_PKG=<nix/shen-jit.nix output> sh checks/check-g2s-thorn.sh
#
#   1. `make test-thorn` equivalent: shen-jit's tests/thorn.sh (copied from the pinned source into
#      share/shen-jit) on the pinned shen-jit-stlib and the 43.7 kernel's lib/thorn, against the
#      source's tests/thorn.expected (verdicts and inference counts of 7 problem sets). G2S-R5:
#      under an external timeout, in thorn.sh's own mktemp -d copy, run twice; both runs must
#      match the expected file (so the counts are equal across runs). A timeout is UNKNOWN and
#      fails the check.
#   2. thorn-run's verdict mapping (nix/thorn-run.sh):
#        P   [[~ [~ p]] => p]                    -> VERDICT=PROVED, equal counts on both runs
#        U   [p => q]                            -> VERDICT=UNKNOWN reason=unproved-at-depth
#        TH  the rev1 UNIQ-STEP goal, timeout 5s -> VERDICT=UNKNOWN reason=timeout, both runs
#                                                   rc=124 (never "unproved")
#        E   a goal file that raises an error    -> VERDICT=ERROR (non-zero exit, no sentinel)
set -eu
: "${SHEN_PKG:?set SHEN_PKG to the nix/shen-jit.nix output}"
KERNEL=$SHEN_PKG/share/shen/kernel
SJS=$SHEN_PKG/bin/shen-jit-stlib
TR=$SHEN_PKG/bin/thorn-run
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail=0
bad() { echo "FAIL g2s-thorn: $*" >&2; fail=1; }

echo "== 1. test-thorn (tests/thorn.sh against tests/thorn.expected), two runs"
for i in 1 2; do
  set +e
  timeout 900 sh "$SHEN_PKG/share/shen-jit/thorn.sh" "$SJS" "$KERNEL" > "$T/test-thorn.$i.log" 2>&1
  rc=$?
  set -e
  tail -3 "$T/test-thorn.$i.log"
  if [ "$rc" -eq 124 ]; then echo "UNKNOWN g2s-thorn: test-thorn run $i timed out"; fail=1
  elif [ "$rc" -ne 0 ]; then bad "test-thorn run $i exit $rc"
  else
    grep -q -x 'thorn: 35 problems match' "$T/test-thorn.$i.log" || bad "test-thorn run $i: expected 'thorn: 35 problems match'"
  fi
done

echo "== 2. thorn-run verdict mapping"
# tr_case NAME SECS WANT_RC WANT_REGEX FILE
tr_case() {
  set +e
  "$TR" -t "$2" -o "$T/$1" "$5" > "$T/$1.log" 2>&1
  rc=$?
  set -e
  cat "$T/$1.log"
  [ "$rc" -eq "$3" ] || bad "case $1: thorn-run exit $rc, want $3"
  tail -1 "$T/$1.log" | grep -q -E "$4" || bad "case $1: last line does not match [$4]"
}
cat > "$T/p.shen" <<'EOF'
(thorn.defaults)
(output "P ~A~%" (<-kb [[~ [~ p]] => p]))
EOF
tr_case P 120 0 '^thorn-run: VERDICT=PROVED .*counts-equal=yes' "$T/p.shen"

cat > "$T/u.shen" <<'EOF'
(thorn.defaults)
(output "U ~A~%" (<-kb [p => q]))
EOF
tr_case U 120 3 '^thorn-run: VERDICT=UNKNOWN reason=unproved-at-depth' "$T/u.shen"

cat > "$T/th.shen" <<'EOF'
(thorn.defaults)
(kb-> [
  [all x [~ [lt x x]]]
  [all x [all y [[lt x y] => [~ [le y x]]]]]
  [all x [all y [all z [[[le x y] & [lt y z]] => [lt x z]]]]]
  [all x [eqi x x]]
  [all x [all y [[eqi x y] => [eqi y x]]]]
  [all x [all y [all z [[[eqi x y] & [eqi y z]] => [eqi x z]]]]]
  [all j [all n [~ [as e j n]]]]
  [all s [all i [lt [c s] [c [cr s i]]]]]
  [all s [all i [as [cr s i] i [c s]]]]
  [all s [all i [all j [all n [[as [cr s i] j n] => [[as s j n] v [[eqi j i] & [[le n [c s]] & [le [c s] n]]]]]]]]]
  [all s [[inv s] <=> [all j [all n [[as s j n] => [lt n [c s]]]]]]]
  [all s [[uniq s] <=> [all j [all k [all n [[[as s j n] & [as s k n]] => [eqi j k]]]]]]]
  ])
(output "TH ~A~%" (<-kb [all s [all i [[[inv s] & [uniq s]] => [uniq [cr s i]]]]]))
EOF
tr_case TH 5 3 '^thorn-run: VERDICT=UNKNOWN reason=timeout' "$T/th.shen"
for i in 1 2; do
  grep -q "^thorn-run: run $i rc=124 status=timeout" "$T/TH.log" || bad "case TH: run $i did not time out"
done

cat > "$T/e.shen" <<'EOF'
(thorn.defaults)
(error "g2s-thorn deliberate uncaught error")
EOF
tr_case E 120 2 '^thorn-run: VERDICT=ERROR' "$T/e.shen"

test "$fail" -eq 0 || { echo "FAIL g2s-thorn" >&2; exit 1; }
echo "PASS g2s-thorn: test-thorn matches thorn.expected on both runs; thorn-run maps PROVED/UNKNOWN(unproved)/UNKNOWN(timeout)/ERROR"
