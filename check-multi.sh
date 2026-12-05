#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
racket compiler.rkt ledger.json "$out" ledger-policy.rkt
racket check-mutations.rkt "$out"
mkdir -p "$out/v2"
racket compiler.rkt ledger-v2.json "$out/v2" ledger-policy.rkt
racket multi-oracle.rkt ledger.json "$out"
sanitizers=address,undefined
case "$(uname -s):$(uname -r)" in Darwin:27.*) sanitizers=undefined;; esac
cc -std=c99 -Wall -Wextra -Werror -O2 -DLEDGER_MULTI -I"$out" \
  -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  worker_app.c platform_posix.c -o "$out/worker-san"
cc -std=c99 -Wall -Wextra -Werror -O2 -DLEDGER_MULTI -I"$out/v2" \
  -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
  worker_app.c platform_posix.c -o "$out/worker-v2"
"$out/worker-san" < "$out/multi-input" > "$out/multi-results"
cmp "$out/multi-expected" "$out/multi-results"
if printf '9223372036854775808 0 0 0\n' | "$out/worker-san" > /dev/null; then
  echo "out-of-range frame accepted" >&2; exit 1
fi
racket rollout-compiler.rkt "$out"
erlc -Werror -o "$out" ledger_wire.erl ledger_journal.erl ledger_store.erl
erlc -Werror -pa "$out" -o "$out" ledger_store_journal.erl ledger_store_sim.erl ledger_store_pg.erl ledger_store_check.erl ledger_migration_check.erl
lfec -o "$out" "$out/ledger_ref_multi.lfe" "$out/v2/ledger_ref_v2.lfe" "$out/ledger_rollout.lfe" ledger_ctl.lfe ledger_sup.lfe
OUT="$out" erl -noshell -pa "$out" -eval '
{ok,Cases}=file:consult(filename:join(os:getenv("OUT"),"multi.terms")),
10000=length(Cases),
D=os:getenv("OUT"),
{ok,Sup}=ledger_sup:start_link(filename:join(D,"worker-san"),filename:join(D,"multi.log"),4),
[{ledger,P,worker,_}]=supervisor:which_children(Sup),
invalid=gen_server:call(P,{execute,{0,0,0,1}}),
invalid=gen_server:call(P,{event,0,0,0,9223372036854775808}),
lists:foreach(fun({B,F,E,From,To,A,R})->R=ledger_ref_multi:step(B,F,E,From,To,A),
 R=gen_server:call(P,{event,E,From,To,A}) end,Cases),
io:format("PASS 10000 multi-account native, LFE and OTP oracle comparisons~n"),
ledger_store_check:run(filename:join(D,"worker-san")), ledger_migration_check:run(D),halt().'
