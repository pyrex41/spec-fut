#!/bin/sh
set -eu
raco test compiler.rkt protocol-rules.rkt layout.rkt rollout-compiler.rkt cegis.rkt
./check-rollout.sh
sh check-dst.sh
sh check-ledger.sh
