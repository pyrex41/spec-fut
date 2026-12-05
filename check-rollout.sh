#!/bin/sh
set -eu
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
racket rollout-compiler.rkt "$dir"
cmp "$dir/rollout.maude" rollout.maude
cmp "$dir/ledger_rollout.lfe" ledger_rollout.lfe
report=$(maude -no-banner -no-advise -no-ansi-color "$dir/rollout.maude" 2>&1)
printf '%s\n' "$report"
case "$report" in *Warning*|*Error*) exit 1;; esac
actual=$(printf '%s\n' "$report" | sed -n -e '/^No solution\.$/s/.*/no/p' -e '/^Solution 1 /s/.*/yes/p')
test "$actual" = "$(printf 'no\nyes\nno\nyes')"
