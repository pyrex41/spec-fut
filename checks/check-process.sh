#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
PROCESS_OUT="$out" raco test compiler/process-test.rkt
erlc -Werror -o "$out" "$out/ledger_process.erl"
erl -noshell -pa "$out" -eval '
{true,3,[0,0,1,0,2,1]}=ledger_process:run([4,5,6,7],0,[5]),
{false,9223372036854775805,[0,0,1,0,2,1,9223372036854775802,3]}=ledger_process:run([4,5,6,7,9223372036854775807,100],0,[5]),
fallback=ledger_process:run([6],0,[6]), halt().'
mkdir "$out/generic"
cp checks/process-generic.c "$out/generic/process.c"
for kind in generic fused; do
  src="$out"
  if [ "$kind" = generic ]; then src="$out/generic"; fi
  cc -O2 -std=c99 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -I"$src" checks/process-bench.c -o "$out/$kind-bin"
  wc -c "$src/process.c" "$out/$kind-bin"
  "$out/$kind-bin" > "$out/$kind.txt"
  cat "$out/$kind.txt"
  cut -d' ' -f1 "$out/$kind.txt" > "$out/$kind.sum"
done
cmp "$out/generic.sum" "$out/fused.sum"
