#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
racket compiler.rkt ledger.json "$out" ledger-policy.rkt
cc -std=c99 -Wall -Wextra -Werror -ffreestanding -DLEDGER_MULTI -I"$out" -c worker_app.c -o "$out/worker.o"
cc -std=c99 -Wall -Wextra -Werror -ffreestanding -DLEDGER_MULTI -DLEDGER_SOLO5_BLOCK -I"$out" -c platform_solo5.c -o "$out/solo5.o"
cc -std=c99 -Wall -Wextra -Werror -I"$out" solo5-mock.c "$out/worker.o" "$out/solo5.o" -o "$out/mock"
"$out/mock"
