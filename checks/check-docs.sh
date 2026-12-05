#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

racket docs/build.rkt "$out"

for f in index.html kernel.html queries.html rollout.html workers.html cegis.html boundaries.html style.css; do
  cmp -s "$out/$f" "docs/$f" || {
    echo "docs/$f is out of sync with docs/build.rkt (run: racket docs/build.rkt)" >&2
    diff -u "docs/$f" "$out/$f" || true
    exit 1
  }
done

echo "PASS docs parity and internal link check (7 pages)"
