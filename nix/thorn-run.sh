#!@sh@
# thorn-run (G2S-00; G2S-R5, G2S-DESIGN §4.3 "Running THORN reproducibly"). Installed by
# nix/shen-jit.nix with the @...@ paths filled in. SUPPORTING evidence only: no THORN result
# raises a status in G2.
#
#   thorn-run [-t SECS] [-o OUTDIR] FILE.shen...
#
# Loads the pinned THORN (the 43.7 kernel's lib/thorn, THORN20.shen sha256 ddc35784...3f9e3a) into
# shen-jit-stlib with shen-jit's tests/thorn-setup.shen (depth 20, *time-allowed* 1e6, so THORN's
# own get-time check never fires first), then each FILE in order. Every run:
#   - sits under an external coreutils `timeout SECS` (default 60);
#   - runs in a private `mktemp -d` CWD holding a copy of lib/thorn and the FILEs, so prf.txt is
#     private; it is kept as OUTDIR/runN.prf.txt (OUTDIR defaults to a new temp dir);
#   - ends with a per-run sentinel nonce, printed by a final -e after the last FILE (G2S-R1).
# Two runs. Per run: exit 124 = timeout; another non-zero exit, a missing sentinel, or a
# "type error" / "maximum inferences" line = ERROR. Verdict, printed as the last line:
#   thorn-run: VERDICT=ERROR ...    any run ERROR (exit 2)
#   thorn-run: VERDICT=UNKNOWN ...  any run timed out, or a goal "is unproved" (depth exhausted),
#                                   or the inference counts differ between the runs (exit 3)
#   thorn-run: VERDICT=PROVED ...   both runs finished, no goal unproved, at least one inference
#                                   count line, and equal counts on both runs (exit 0)
# A timeout is UNKNOWN, never "unproved".
set -u
STLIB=@stlib@
KERNEL=@kernel@
SETUP=@setup@
TIMEOUT=@timeout@
secs=60
outdir=
while [ $# -gt 0 ]; do
  case "$1" in
    -t) secs=$2; shift 2 ;;
    -o) outdir=$2; shift 2 ;;
    --) shift; break ;;
    -*) echo "thorn-run: unknown option $1" >&2; exit 2 ;;
    *) break ;;
  esac
done
[ $# -gt 0 ] || { echo "usage: thorn-run [-t SECS] [-o OUTDIR] FILE.shen..." >&2; exit 2; }
for f in "$@"; do [ -f "$f" ] || { echo "thorn-run: no file $f" >&2; exit 2; }; done
[ -n "$outdir" ] || outdir=$(mktemp -d)
mkdir -p "$outdir"

nonce() { od -An -N8 -tx1 /dev/urandom | tr -d ' \n'; }
counts() { tr -d '\r' < "$1" | grep -a -E '^[0-9]+ inferences' | sed 's/, equality.*//'; }

err=0; tmo=0; unproved=0
for i in 1 2; do
  w=$(mktemp -d)
  cp -R "$KERNEL/lib/thorn/." "$w/"
  chmod -R u+w "$w"
  cp "$SETUP" "$w/setup.shen"
  n=0
  for f in "$@"; do n=$((n + 1)); cp "$f" "$w/goal$n.shen"; done
  tok=$(nonce)
  args="eval -l setup.shen"
  k=1; while [ "$k" -le "$n" ]; do args="$args -l goal$k.shen"; k=$((k + 1)); done
  # shellcheck disable=SC2086
  ( cd "$w" && "$TIMEOUT" "$secs" "$STLIB" $args -e "(output \"THORN-RUN-END ~A~%\" \"$tok\")" ) \
    > "$outdir/run$i.out" 2>&1
  rc=$?
  [ -f "$w/prf.txt" ] && cp "$w/prf.txt" "$outdir/run$i.prf.txt"
  rm -rf "$w"
  status=ok
  if [ "$rc" -eq 124 ]; then status=timeout; tmo=1
  elif [ "$rc" -ne 0 ]; then status=error-exit-$rc; err=1
  elif ! grep -a -q "^THORN-RUN-END $tok\$" "$outdir/run$i.out"; then status=error-no-sentinel; err=1
  elif grep -a -q -E 'type error|maximum inferences' "$outdir/run$i.out"; then status=error-text; err=1
  fi
  grep -a -q 'is unproved' "$outdir/run$i.out" && unproved=1
  counts "$outdir/run$i.out" > "$outdir/run$i.counts"
  echo "thorn-run: run $i rc=$rc status=$status counts=$(tr '\n' ' ' < "$outdir/run$i.counts")"
done
same=no; cmp -s "$outdir/run1.counts" "$outdir/run2.counts" && same=yes
summary="timeout=${secs}s counts-equal=$same out=$outdir"
if [ "$err" -eq 1 ]; then echo "thorn-run: VERDICT=ERROR $summary"; exit 2; fi
if [ "$tmo" -eq 1 ]; then echo "thorn-run: VERDICT=UNKNOWN reason=timeout $summary"; exit 3; fi
if [ "$unproved" -eq 1 ]; then echo "thorn-run: VERDICT=UNKNOWN reason=unproved-at-depth $summary"; exit 3; fi
if [ "$same" != yes ]; then echo "thorn-run: VERDICT=UNKNOWN reason=counts-differ $summary"; exit 3; fi
if [ ! -s "$outdir/run1.counts" ]; then echo "thorn-run: VERDICT=UNKNOWN reason=no-inference-count $summary"; exit 3; fi
echo "thorn-run: VERDICT=PROVED $summary"
exit 0
