#!/bin/sh
set -eu
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
for threshold in 1 2 5; do
  racket rollout-compiler.rkt "$dir" "$threshold"
  cmp "$dir/ledger_rollout.lfe" ledger_rollout.lfe
  if [ "$threshold" = 2 ]; then cmp "$dir/rollout.maude" rollout.maude; fi
  report=$(maude -no-banner -no-advise -no-ansi-color "$dir/rollout.maude" 2>&1)
  printf 'K=%s\n%s\n' "$threshold" "$report"
  case "$report" in *Warning*|*Error*) exit 1;; esac
  actual=$(printf '%s\n' "$report" | sed -n -e '/^No solution\.$/s/.*/no/p' -e '/^Solution 1 /s/.*/yes/p')
  test "$actual" = "$(printf 'no\nyes\nyes\nno\nno\nyes')"
done
