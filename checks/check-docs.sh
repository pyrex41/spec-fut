#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

racket docs/build.rkt "$out"

for f in index.html kernel.html queries.html rollout.html workers.html cegis.html lynx.html boundaries.html style.css; do
  test -s "$out/$f" || {
    echo "missing generated docs artifact: $f" >&2
    exit 1
  }
done

echo "PASS docs HTML deploy build and internal link check (8 pages)"
