#!/bin/sh
# Normalize the failure text of a flake-check log into a stable set of tuples
#   <check> TAB <file:line> TAB <first message line>
# (G1 DAG ground rule 3 / CRITIC-PATCH 1, 2). Store hashes, temp paths, column
# numbers and the "N/M test failures" count are dropped, so the set only changes
# when a failure appears or disappears.
#
# Usage:
#   red-four-normalize.sh <check> <log>...        print the sorted tuple set
#   red-four-normalize.sh --subset [--rc N] <baseline> <check> <log>...
#       exit 1 (and print the new tuples) unless every tuple is in <baseline>.
#       --rc N is the exit status of the nix build that wrote the log. Pass it:
#       a nonzero rc with no parsed failure, or a timeout/signal rc (124, >128),
#       adds an UNPARSED tuple, as does a nonzero rc whose log has no nix
#       "error:" line, so a truncated or killed run cannot pass.
#   red-four-normalize.sh --cegis-exact <check> <log>...
#       exit 1 unless the cegis.rkt failure locations are exactly :198 :209 :221
#
# Logs are `nix build -L` output (lines prefixed "<name>-check> "). If a log has
# no prefixed lines, the "       > " tail that nix prints on failure is used.
# Fail closed: an UNPARSED tuple (never in a baseline) is emitted when the log
# shows a failure (any nix "error:" line, e.g. eval errors, "error: timed out",
# "error: interrupted by the user", or "builder failed") but no failure could be
# parsed, and when the log has no builder output at all. An empty or unreadable
# log is a usage error (exit 2). So an unknown failure mode cannot pass as
# "no worse". Exception: with --rc 0 (nix reported success) an empty log or one
# without builder output is a cached success and yields no tuples.
#
# Match granularity: rackunit failures key on file:line. Uncaught errors with
# no "path:line: " prefix key on module (or "-") plus first message line only,
# so a new uncaught error in the same module with the same message is absorbed
# by the baseline tuple.
#
# Host tool (run on logs by the check owner); not used inside any flake check.
set -eu
export LC_ALL=C
unset RF_RC  # set only by --subset --rc

usage() { sed -n '2,33p' "$0" >&2; exit 2; }

normalize() {
  check=$1; shift
  [ $# -ge 1 ] || usage
  # validate outside the pipeline below, where an exit would be lost
  for log in "$@"; do
    [ -r "$log" ] || { echo "red-four-normalize: cannot read $log" >&2; exit 2; }
    # an empty log is only acceptable as a cached success (--rc 0)
    [ -s "$log" ] || [ "${RF_RC:-}" = 0 ] || { echo "red-four-normalize: empty log $log" >&2; exit 2; }
  done
  for log in "$@"; do
    awk -v check="$check" -v rc="${RF_RC:-}" '
      function clean(s) {
        gsub(/\/nix\/store\/[a-z0-9]+-[^\/ ]*\//, "", s)
        gsub(/(\/private)?\/(tmp|var\/folders|build|nix\/var\/nix\/builds)\/[^ :"]*/, "<tmp>", s)
        sub(/[ \t\r]+$/, "", s)
        return s
      }
      function emit(loc, msg) {
        msg = clean(msg); sub(/^[ \t]+/, "", msg)
        if (msg == "") msg = "<no message>"
        print check "\t" loc "\t" msg
        n_emit++
      }
      function benign(s) {
        return s ~ /^raco test: / || s ~ /^[0-9]+\/[0-9]+ test failures?$/ ||
               s ~ /: raco test: non-zero exit: [0-9]+$/ || s ~ /^[0-9]+ tests? passed$/
      }
      # loc from a leading "path:line[:col]: " in a message, else the fallback
      function split_loc(s, fallback,   m) {
        if (match(s, /^[^ :]+\.[a-z]+:[0-9]+(:[0-9]+)?: /)) {
          m = substr(s, 1, RLENGTH - 2); s = substr(s, RLENGTH + 1)
          if (m ~ /:[0-9]+:[0-9]+$/) sub(/:[0-9]+$/, "", m)
          LOC = m; MSG = s; return
        }
        LOC = fallback; MSG = s
      }
      { raw[NR] = $0 }
      END {
        nb = 0
        for (i = 1; i <= NR; i++) if (raw[i] ~ /^[A-Za-z0-9_.+-]+-check> /) nb++
        n = 0
        for (i = 1; i <= NR; i++) {
          s = raw[i]
          if (nb > 0) { if (s !~ /^[A-Za-z0-9_.+-]+-check> /) continue; sub(/^[A-Za-z0-9_.+-]+-check> /, "", s) }
          else { if (s !~ /^       > /) continue; sub(/^       > /, "", s) }
          L[++n] = clean(s)
        }
        # any nix error line outside builder output marks the build failed
        failed = 0
        for (i = 1; i <= NR; i++) {
          t = raw[i]; gsub(/\033\[[0-9;]*[A-Za-z]|\r/, " ", t)
          if (t ~ /^ ?[A-Za-z0-9_.+-]+-check> /) continue
          if (t ~ /(^|[^A-Za-z0-9_])error: / || t ~ /builder failed with exit code/) failed = 1
        }

        cur = "-"; inblk = 0
        for (i = 1; i <= n; i++) {
          s = L[i]
          if (s ~ /^--------------------$/) {
            if (!inblk) { inblk = 1; kind = ""; loc = ""; msg = ""; gap = 0; continue }
            if (kind != "") emit(loc == "" ? cur : loc, msg)
            inblk = 0; continue
          }
          if (inblk) {
            if (s ~ /^(ERROR|FAILURE)$/) { kind = s; continue }
            if (s ~ /^location: /) {
              t = s; sub(/^location: +/, "", t); sub(/:[0-9]+$/, "", t); loc = t; continue
            }
            if (s ~ /^message: /) {
              t = s; sub(/^message: +/, "", t); gsub(/^"|"$/, "", t); if (msg == "") msg = t; continue
            }
            if (s == "") { gap = 1; continue }
            if (gap && msg == "" && s !~ /^[ \t]/) msg = s
            continue
          }
          if (match(s, /^raco test: \(submod \(file "[^"]+"\) test\)$/)) {
            t = s; sub(/^raco test: \(submod \(file "/, "", t); sub(/"\) test\)$/, "", t); cur = t; continue
          }
          # uncaught error: the nearest non-indented line above a "context...:" line
          if (s ~ /^[ \t]+context\.\.\.:$/) {
            for (j = i - 1; j >= 1; j--) if (L[j] !~ /^[ \t]/ && L[j] != "") break
            if (j >= 1 && !benign(L[j])) { split_loc(L[j], cur); emit(LOC, MSG); used[j] = 1 }
            continue
          }
        }
        # failure line printed last by a shell-script check (no rackunit block)
        if (failed) {
          for (j = n; j >= 1; j--) if (L[j] !~ /^[ \t]/ && L[j] != "" && L[j] !~ /^--------------------$/) break
          if (j >= 1 && !benign(L[j]) && !used[j]) { split_loc(L[j], "-"); emit(LOC, MSG) }
          if (n_emit == 0) emit("-", "UNPARSED FAILURE")
        }
        # nix exited nonzero (--rc) but the log shows no nix error: truncated
        if (rc != "" && rc != 0 && !failed) emit("-", "UNPARSED NONZERO RC WITHOUT NIX ERROR")
        # no builder output at all (eval error, killed before the build ran)
        # (allowed only with --rc 0: a cached successful build prints nothing)
        if (n == 0 && n_emit == 0 && !(rc != "" && rc == 0)) emit("-", "UNPARSED NO BUILDER OUTPUT")
      }
    ' "$log"
  done | sort -u
}

case "${1:-}" in
  --subset)
    shift; rc=
    if [ "${1:-}" = --rc ]; then
      [ $# -ge 2 ] || usage
      case $2 in ''|*[!0-9]*) usage ;; esac
      rc=$2; shift 2
    fi
    [ $# -ge 3 ] || usage
    base=$1; shift
    [ -r "$base" ] || { echo "red-four-normalize: cannot read $base" >&2; exit 2; }
    tmp=${TMPDIR:-/tmp}/red-four.$$; trap 'rm -f "$tmp"' EXIT
    RF_RC=$rc normalize "$@" > "$tmp"
    if [ -n "$rc" ]; then
      if [ "$rc" -eq 124 ] || [ "$rc" -gt 128 ]; then
        printf '%s\t-\tUNPARSED TIMEOUT OR SIGNAL rc=%s\n' "$1" "$rc" >> "$tmp"
      elif [ "$rc" -ne 0 ] && [ ! -s "$tmp" ]; then
        printf '%s\t-\tUNPARSED FAILURE rc=%s\n' "$1" "$rc" >> "$tmp"
      fi
      sort -u -o "$tmp" "$tmp"
    fi
    new=$(sort -u "$base" | comm -13 - "$tmp")
    if [ -n "$new" ]; then
      echo "red-four-normalize: tuples not in $base:" >&2; printf '%s\n' "$new"; exit 1
    fi
    echo "red-four-normalize: $1 subset of $base ($(wc -l < "$tmp" | tr -d ' ') tuples)" ;;
  --cegis-exact)
    [ $# -ge 3 ] || usage
    shift
    got=$(normalize "$@" | awk -F'\t' '$2 ~ /(^|\/)cegis\.rkt:/ { print $2 }' | sort -u | tr '\n' ' ')
    want="compiler/cegis.rkt:198 compiler/cegis.rkt:209 compiler/cegis.rkt:221 "
    if [ "$got" != "$want" ]; then
      echo "red-four-normalize: cegis failure set is [$got], want [$want]" >&2; exit 1
    fi
    echo "red-four-normalize: $1 cegis failure set exact: $want" ;;
  -h|--help|"") usage ;;
  -*) usage ;;
  *) normalize "$@" ;;
esac
