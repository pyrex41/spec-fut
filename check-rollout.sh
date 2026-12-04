#!/bin/sh
set -eu
report=$(maude -no-banner -no-advise -no-ansi-color rollout.maude 2>&1)
printf '%s\n' "$report"
case "$report" in *Warning*|*Error*) exit 1;; esac
test "$(printf '%s\n' "$report" | grep -c '^No solution\.')" = 1
test "$(printf '%s\n' "$report" | grep -c '^Solution 1 ')" = 1
