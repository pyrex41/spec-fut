#!/bin/sh
set -eu
raco test compiler/sequent.rkt compiler/compiler.rkt compiler/kir-verify.rkt \
  compiler/protocol-rules.rkt compiler/layout.rkt compiler/rollout-compiler.rkt \
  compiler/cegis.rkt compiler/q-schema.rkt compiler/q-core.rkt compiler/q-render.rkt \
  compiler/q-rules.rkt compiler/q-datalog.rkt compiler/q-compiler.rkt
sh checks/check-rollout.sh
sh checks/check-dst.sh
sh checks/check-layout.sh
sh checks/check-solo5.sh
sh checks/check-ledger.sh
sh checks/check-query.sh
sh checks/check-postgres.sh
sh checks/check-docs.sh
