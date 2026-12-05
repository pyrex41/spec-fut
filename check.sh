#!/bin/sh
set -eu
raco test core.rkt sequent.rkt compiler.rkt protocol-rules.rkt layout.rkt rollout-compiler.rkt cegis.rkt
./check-rollout.sh
sh check-dst.sh
sh check-layout.sh
sh check-solo5.sh
sh check-ledger.sh
