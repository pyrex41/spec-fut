#!/bin/sh
set -eu
raco test core.rkt sequent.rkt compiler.rkt protocol-rules.rkt layout.rkt rollout-compiler.rkt cegis.rkt q-core.rkt q-rules.rkt q-datalog.rkt q-compiler.rkt
./check-rollout.sh
sh check-dst.sh
sh check-layout.sh
sh check-solo5.sh
sh check-ledger.sh
sh check-query.sh
sh check-postgres.sh
