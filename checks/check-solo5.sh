#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$out" specs/ledger-policy.rkt
cc -std=c99 -Wall -Wextra -Werror -ffreestanding -I"$out" -Iworker -c worker/worker_app.c -o "$out/worker.o"
cc -std=c99 -Wall -Wextra -Werror -ffreestanding -DLEDGER_SOLO5_BLOCK -I"$out" -Iworker -c worker/platform_solo5.c -o "$out/solo5.o"
cc -std=c99 -Wall -Wextra -Werror -I"$out" -Iworker checks/solo5-mock.c "$out/worker.o" "$out/solo5.o" -o "$out/mock"
"$out/mock"
