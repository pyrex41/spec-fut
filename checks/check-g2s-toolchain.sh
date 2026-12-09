#!/bin/sh
# checks.g2s-toolchain (G2S-00; G2S-DAG row G2S-00, G2S-DESIGN §6 item 7).
#
#   SHEN_PKG=<nix/shen-jit.nix output> sh checks/check-g2s-toolchain.sh
#
# Asserts the pinned Shen toolchain from its outputs, independently of the assertions inside
# nix/shen-jit.nix (the literals below are repeated on purpose):
#   1. kernel identity: share/shen/kernel/VERSION = 43.7; klambda/stlib.kl sha256 = the
#      stlib/stlib.kl line of the shen-jit source's generated.sha256 (ties the kernel tarball to
#      the seed); lib/thorn/THORN20.shen sha256 = ddc35784...3f9e3a (full hash below).
#   2. seed: the manifest the build computed (`make check-generated`) equals the source's
#      generated.sha256, and the build log says so.
#   3. binaries: `(version)` = "43.7" and `(port)` = "0.12" from both shen-jit and
#      shen-jit-stlib; their sha256 is printed (recorded in evidence, not pinned: a pinned
#      binary hash would be a new golden).
#   4. known behaviour of the 43.7 pin, asserted so that a kernel or port bump that changes it is
#      noticed (G2S-DESIGN §2.3 and §6; the DSL's lint and limbs rely on these):
#        R1  "c#34;" in a string reads as a double quote
#        R2  the int reader: 9223372036854775807 reads as the float 9.223372036854776e18, and
#            integer? still answers true on it (the float hazard)
#        R3  the 2^61 conflation: (= 2^61-1 2^61) is false, (= 2^61+1 2^61) is true
#        R4  1e3 reads as 1000
#        M1  macro input: (and a b c), (or a b c), (let x 1 y 2 x) and [some X] reach a DSL
#            macro as [and a [and b c]], [or a [or b c]], [let x 1 [let y 2 x]],
#            [cons some [cons X []]] (unchanged by 43.5's "[43.5] Changed" macro rework)
#        T1  maxinferences does not bound THORN: with (maxinferences 500), the rev1 BASE goal is
#            PROVED by thorn-run (G2S-R5: timeout, private CWD, two runs, equal counts) and
#            shen.*infs* ends above 500 on both runs
# Every Shen leg follows G2S-R1: green only with the per-run sentinel nonce on stdout, no
# "type error" / "maximum inferences" text, and exit 0. A leg that times out prints an UNKNOWN
# line and fails the check: a timeout never passes.
set -eu
: "${SHEN_PKG:?set SHEN_PKG to the nix/shen-jit.nix output}"
KERNEL=$SHEN_PKG/share/shen/kernel
SJ=$SHEN_PKG/bin/shen-jit
SJS=$SHEN_PKG/bin/shen-jit-stlib
THORN_SHA256=ddc357841491be70ecea12739d96b4156c4573881ae4955616653e83663f9e3a
KERNEL_VERSION=43.7
PORT=0.12
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail=0
bad() { echo "FAIL g2s-toolchain: $*" >&2; fail=1; }
sha() { sha256sum "$1" | cut -d' ' -f1; }
nonce() { od -An -N8 -tx1 /dev/urandom | tr -d ' \n'; }

# leg NAME BINARY ARGS...: run one Shen leg under G2S-R1; output in $T/NAME.out.
leg() {
  n=$1; shift
  tok=$(nonce)
  set +e
  ( cd "$T" && timeout 300 "$@" -e "(output \"G2S-END ~A~%\" \"$tok\")" ) > "$T/$n.out" 2>&1
  rc=$?
  set -e
  if [ "$rc" -eq 124 ]; then echo "UNKNOWN g2s-toolchain: leg $n timed out"; fail=1; return 0; fi
  [ "$rc" -eq 0 ] || bad "leg $n exit $rc"
  grep -a -q "^G2S-END $tok\$" "$T/$n.out" || bad "leg $n: no end-of-load sentinel"
  if grep -a -q -E 'type error|maximum inferences' "$T/$n.out"; then bad "leg $n: type error / maximum inferences text"; fi
  return 0
}
expect() { # NAME LINE: LINE must occur as a whole line of NAME's output
  grep -a -x -F -q -- "$2" "$T/$1.out" || bad "leg $1: expected the line [$2]"
}

echo "== 1. kernel identity"
v=$(cat "$KERNEL/VERSION")
echo "kernel VERSION $v"
[ "$v" = "$KERNEL_VERSION" ] || bad "kernel VERSION is $v, not $KERNEL_VERSION"
want=$(awk '$2 == "stlib/stlib.kl" {print $1}' "$SHEN_PKG/share/shen-jit/generated.sha256.source")
got=$(sha "$KERNEL/klambda/stlib.kl")
echo "kernel klambda/stlib.kl $got (source manifest $want)"
[ -n "$want" ] && [ "$got" = "$want" ] || bad "kernel stlib.kl does not match the seed manifest"
got=$(sha "$KERNEL/lib/thorn/THORN20.shen")
echo "THORN20.shen $got"
[ "$got" = "$THORN_SHA256" ] || bad "THORN20.shen sha256 $got, want $THORN_SHA256"

echo "== 2. seed (make check-generated)"
if cmp -s "$SHEN_PKG/share/shen-jit/generated.sha256.source" "$SHEN_PKG/share/shen-jit/generated.sha256.built"; then
  echo "built manifest = source generated.sha256 ($(wc -l < "$SHEN_PKG/share/shen-jit/generated.sha256.source" | tr -d ' ') files)"
else
  bad "built generated manifest differs from the source's generated.sha256"
fi
grep -q '^generated files match generated.sha256$' "$SHEN_PKG/share/shen-jit/check-generated.log" ||
  bad "check-generated log lacks the match line"

echo "== 3. binaries"
echo "shen-jit       $(sha "$SJ")"
echo "shen-jit-stlib $(sha "$SJS")"
for b in shen-jit shen-jit-stlib; do
  leg "version-$b" "$SHEN_PKG/bin/$b" eval -e '(output "VERSION ~A PORT ~A~%" (version) (port))'
  expect "version-$b" "VERSION $KERNEL_VERSION PORT $PORT"
done

echo "== 4. known behaviour"
cat > "$T/reader.shen" <<'EOF'
(output "R1 ~A~%" "ab c#34; cd")
(output "R2 ~A ~A~%" 9223372036854775807 (integer? 9223372036854775807))
(output "R3 ~A ~A~%" (= 2305843009213693951 2305843009213693952) (= 2305843009213693953 2305843009213693952))
(output "R4 ~S~%" 1e3)
EOF
leg reader "$SJ" eval -l reader.shen
expect reader 'R1 ab " cd'
expect reader 'R2 9.223372036854776e18 true'
expect reader 'R3 false true'
expect reader 'R4 1000'

cat > "$T/macros.shen" <<'EOF'
(defmacro g2s-show-macro
  [g2s-show Tag X] -> [output "~A ~S~%" Tag [g2s-quote X]])
(defmacro g2s-quote-macro
  [g2s-quote X] -> (shen.rcons_form X))
EOF
cat > "$T/nesting.shen" <<'EOF'
(g2s-show "M-and" (and a b c))
(g2s-show "M-or" (or a b c))
(g2s-show "M-let" (let x 1 y 2 x))
(g2s-show "M-ctor" [some X])
EOF
leg nesting "$SJ" eval -l macros.shen -l nesting.shen
expect nesting 'M-and [and a [and b c]]'
expect nesting 'M-or [or a [or b c]]'
expect nesting 'M-let [let x 1 [let y 2 x]]'
expect nesting 'M-ctor [cons some [cons X []]]'

cat > "$T/thorn-cap.shen" <<'EOF'
(maxinferences 500)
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
(output "BASE ~A~%" (<-kb [[inv e] & [uniq e]]))
(output "INFS ~A~%" (value shen.*infs*))
EOF
set +e
"$SHEN_PKG/bin/thorn-run" -t 120 -o "$T/thorn-cap" "$T/thorn-cap.shen" > "$T/thorn-cap.log" 2>&1
rc=$?
set -e
cat "$T/thorn-cap.log"
case "$rc" in
  0) ;;
  3) if grep -q 'reason=timeout' "$T/thorn-cap.log"; then echo "UNKNOWN g2s-toolchain: T1 timed out"; fail=1
     else bad "T1: thorn-run verdict not PROVED"; fi ;;
  *) bad "T1: thorn-run exit $rc" ;;
esac
for i in 1 2; do
  grep -a -x -q 'BASE true' "$T/thorn-cap/run$i.out" || bad "T1 run $i: BASE not proved"
  infs=$(grep -a '^INFS ' "$T/thorn-cap/run$i.out" | head -1 | cut -d' ' -f2)
  echo "T1 run $i: shen.*infs* = ${infs:-none} with (maxinferences 500)"
  case "$infs" in ''|*[!0-9]*) bad "T1 run $i: no integer INFS line" ;;
    *) [ "$infs" -gt 500 ] || bad "T1 run $i: shen.*infs* $infs <= 500: maxinferences now bounds THORN (update G2S-R5 / G2S-DESIGN §4.3)" ;;
  esac
done

test "$fail" -eq 0 || { echo "FAIL g2s-toolchain" >&2; exit 1; }
echo "PASS g2s-toolchain: kernel $KERNEL_VERSION, port $PORT, THORN20 $THORN_SHA256, seed matches generated.sha256, R1-R4 M1 T1 hold"
