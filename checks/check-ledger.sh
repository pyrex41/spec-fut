#!/bin/sh
set -eu
. ./checks/check-native.sh
racket compiler/store-schema.rkt > "$out/schema.sql"
cmp generated/schema.sql "$out/schema.sql"

mkdir -p "$out/v2"
racket compiler/compiler.rkt specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt

cc -std=c99 -Wall -Wextra -Werror -O0 -I"$out" -Iworker worker/worker_app.c worker/platform_posix.c -o "$out/worker0"
cc -std=c99 -Wall -Wextra -Werror -O2 -I"$out" -Iworker worker/worker_app.c worker/platform_posix.c -o "$out/worker2"
sanitized worker/platform_posix.c -o "$out/worker-san"
cc -std=c99 -Wall -Wextra -Werror -O2 -fsanitize="$sanitizers" \
  -fno-sanitize-recover=all -fno-omit-frame-pointer -I"$out/v2" -Iworker \
  worker/worker_app.c worker/platform_posix.c -o "$out/worker-v2"
cc -std=c99 -Wall -Wextra -Werror checks/shadow-fault.c -o "$out/fault"

erlc -Werror -o "$out" runtime/ledger_wire.erl runtime/ledger_journal.erl runtime/ledger_store.erl \
  "$out/ledger_rollout.erl" "$out/ledger_ref.erl" "$out/v2/ledger_ref_v2.erl" \
  runtime/ledger_transport_port.erl runtime/ledger_ctl.erl runtime/ledger_sup.erl
erlc -Werror -pa "$out" -o "$out" runtime/ledger_store_journal.erl runtime/ledger_store_sim.erl \
  runtime/ledger_store_pg.erl checks/ledger_store_check.erl checks/ledger_migration_check.erl

racket checks/oracle.rkt specs/ledger.json "$out"
# Golden pins (G1-03). Failures are deferred so the independent catchers below
# (worker cmp, Erlang replay, literal asserts) still run and report.
golden=0
sh checks/check-golden.sh files checks/golden/emit-old.sha256 "$out" || golden=1
sh checks/check-golden.sh files checks/golden/ledger-v1.sha256 "$out" || golden=1
mkdir -p "$out/v2-oracle"
racket checks/oracle.rkt specs/ledger-v2.json "$out/v2-oracle"
sh checks/check-golden.sh files checks/golden/ledger-v2.sha256 "$out/v2-oracle" || golden=1
"$out/worker-san" < "$out/oracle-input" > "$out/oracle-results"
cmp "$out/oracle-expected" "$out/oracle-results"

# Side-by-side pe backend (G1-11a): kernel.c is the C lowering of the residual,
# written under <out>/pe/ by `--backend pe`, and worker_app.c takes its -DKIR_PE
# path (abi_valid/abi_step). Only -I<dir>/pe: the legacy kernel.c and
# account_capacity.h must not be reachable from these builds. `--backend pe`
# also rewrites <dir>/pe/<module>.erl with the same bytes the templates compile
# wrote there (G1-11b; pe-c-test.rkt pins the byte identity), so the pe Erlang
# replay below runs on the pe backend's Erlang.
racket compiler/compiler.rkt --backend pe specs/ledger.json "$out" specs/ledger-policy.rkt
racket compiler/compiler.rkt --backend pe specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt
pe_cc() { # $1 pe dir, $2 optimization level, then extra cc arguments
  pe_dir=$1 pe_opt=$2; shift 2
  cc -std=c99 -Wall -Wextra -Werror "$pe_opt" -fsanitize="$sanitizers" -fno-sanitize-recover=all \
    -fno-omit-frame-pointer -DKIR_PE -I"$pe_dir" -Iworker worker/worker_app.c "$@"
}
# Defined global symbols of an object, one per line (Darwin's leading _ stripped).
pe_globals() { ${NM:-nm} -g "$1" | awk 'NF >= 3 && $2 ~ /^[A-TV-Z]$/ { print $3 }' | sed 's/^_//'; }
cc -std=c99 -Wall -Wextra -Werror -O2 -DKIR_PE -I"$out/pe" -Iworker -c worker/worker_app.c -o "$out/pe.o"
cc -std=c99 -Wall -Wextra -Werror -O2 -DKIR_PE -Dworker_app=worker_app_v2 -I"$out/v2/pe" -Iworker \
  -c worker/worker_app.c -o "$out/pe-v2.o"
for pe_pair in "pe.o worker_app" "pe-v2.o worker_app_v2"; do
  set -- $pe_pair
  pe_got=$(pe_globals "$out/$1")
  [ "$pe_got" = "$2" ] || { echo "FAIL pe $1 global symbols: '$pe_got' (want only $2)" >&2; exit 1; }
done
for pe_opt in -O0 -O2; do
  pe_cc "$out/pe" "$pe_opt" worker/platform_posix.c -o "$out/worker-pe$pe_opt"
  pe_cc "$out/v2/pe" "$pe_opt" worker/platform_posix.c -o "$out/worker-pe-v2$pe_opt"
  # The cmp is the catcher; the exit code is checked after it (a lowering bug in
  # the validator would otherwise stop the script before the cmp reports).
  pe_rc=0
  "$out/worker-pe$pe_opt" < "$out/oracle-input" > "$out/pe/oracle-results$pe_opt" || pe_rc=$?
  cmp "$out/oracle-expected" "$out/pe/oracle-results$pe_opt"
  [ "$pe_rc" -eq 0 ]
  "$out/worker-pe-v2$pe_opt" < "$out/v2-oracle/oracle-input" > "$out/v2/pe/oracle-results$pe_opt" || pe_rc=$?
  cmp "$out/v2-oracle/oracle-expected" "$out/v2/pe/oracle-results$pe_opt"
  [ "$pe_rc" -eq 0 ]
done
echo "PASS pe backend: worker-pe and worker-pe-v2 = oracle-expected at -O0 and -O2 (UBSan), only worker_app global"

OUT="$out" erl -noshell -pa "$out" -eval '
D=os:getenv("OUT"),
{ok,Sup}=ledger_sup:start_link(filename:join(D,"worker0"),filename:join(D,"ledger.log"),4),
[{ledger,P,worker,_}]=supervisor:which_children(Sup),
Runtime=fun(Pid)->{P0,S,Policy,B,F}=element(1,sys:get_state(Pid)),{P0,S,element(3,Policy),B,F} end,
Call=fun(E,From,To,A)->gen_server:call(P,{event,E,From,To,A}) end,
Z={0,0,0,0},
{{10,0,0,0},Z,0}=Call(0,0,0,10),
{Old,none,0,{10,0,0,0},Z}=Runtime(P),
{error,_}=gen_server:call(P,{upgrade,filename:join(D,"missing"),1}),
{Old,none,0,{10,0,0,0},Z}=Runtime(P),
Fault=filename:join(D,"fault"),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{Old,{Idle,_},1,{10,0,0,0},Z}=Runtime(P), {os_pid,IdlePid}=erlang:port_info(Idle,os_pid),
os:cmd("kill -KILL "++integer_to_list(IdlePid)),
WaitIdle=fun Wait(0)->error(dead_shadow); Wait(N)->
 case Runtime(P) of {Old,none,0,{10,0,0,0},Z}->ok; _->timer:sleep(10),Wait(N-1) end end,
ok=WaitIdle(500),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{{11,0,0,0},Z,0}=Call(0,0,0,1),{Old,none,0,{11,0,0,0},Z}=Runtime(P),
true=os:putenv("SHADOW_MISMATCH","1"),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{{10,0,0,0},Z,1}=Call(1,0,0,1),{Old,none,0,{10,0,0,0},Z}=Runtime(P),
{Z,Z,1}=Call(1,0,0,10),
shadowing=gen_server:call(P,{upgrade,filename:join(D,"worker2"),100}),
{ok,Cases}=file:consult(filename:join(D,"oracle.terms")),
10000=length(Cases),
Replay=fun(Rows)->lists:foreach(fun({B,F,E,From,To,A,Expected})->
 Expected=ledger_ref:step(B,F,E,From,To,A),Expected=Call(E,From,To,A)
 end,Rows) end,
{BeforePromotion,AtPromotion}=lists:split(99,Cases),
Replay(BeforePromotion), {Old,{Candidate,_},1,_,_}=Runtime(P),
Replay([hd(AtPromotion)]), {Candidate,none,0,_,_}=Runtime(P),
Replay(tl(AtPromotion)),
{New,none,0,FinalB,FinalF}=Runtime(P),true=(New=/=Old),
Id = <<"restart-test">>,
ReceiptB=setelement(1,FinalB,element(1,FinalB)+7),
R={ReceiptB,FinalF,0}=gen_server:call(P,{event,Id,0,0,0,7}),
{ReceiptB,FinalF,-1}=Call(0,0,0,9223372036854775807),
FrozenF=setelement(1,FinalF,1),
{ReceiptB,FrozenF,3}=Call(3,0,0,0),
{ReceiptB,FrozenF,-1}=Call(1,0,0,1),
NextB=setelement(1,ReceiptB,element(1,ReceiptB)+1),
{NextB,FrozenF,0}=Call(0,0,0,1),
Mon=monitor(process,P), {os_pid,OsPid}=erlang:port_info(New,os_pid),
os:cmd("kill -KILL "++integer_to_list(OsPid)),
Down=list_to_existing_atom("DOWN"), receive {Down,Mon,process,P,_}->ok after 5000->error(no_restart) end,
Await=fun Retry(0)->error(no_child); Retry(N)->
 case supervisor:which_children(Sup) of
 [{ledger,Pid,worker,_}] when is_pid(Pid), Pid=/=P -> Pid;
 _ -> timer:sleep(10),Retry(N-1) end end,
Recovered=Await(500), R=gen_server:call(Recovered,{event,Id,0,0,0,7}),
command_id_conflict=gen_server:call(Recovered,{event,Id,0,0,0,1}),
{candidate,idle,0,candidate,100,100,equiv,v1}=element(3,element(1,sys:get_state(Recovered))),
{Restored,none,0,NextB,FrozenF}=Runtime(Recovered),
Worker2=filename:join(D,"worker2"), {name,Worker2}=erlang:port_info(Restored,name),
gen_server:stop(Sup),
io:format("PASS 10000 transitions, live promotion, overflow, frozen withdrawal and SIGKILL recovery~n"),
ledger_store_check:run(filename:join(D,"worker-san")),
ledger_migration_check:run(D),
halt().'

# An interrupted VM can leave disk_log marked unclean. Never repair the only
# copy implicitly: a short trailing fragment alone cannot prove what was lost.
export JOURNAL="$out/unclean"
erl -noshell -pa "$out" -eval '
{J,{0,0,0,0},{0,0,0,0},_,none}=ledger_journal:open({os:getenv("JOURNAL"),4}),
ledger_journal:commit(J,<<"a">>,{0,0,0,1},{{1,0,0,0},{0,0,0,0},0},#{},none),
erlang:halt(0,[{flush,false}]).'
printf '\001\002' >> "$JOURNAL"
cp "$JOURNAL" "$out/before"
erl -noshell -pa "$out" -eval '
try ledger_journal:open({os:getenv("JOURNAL"),4}) of _ -> halt(1)
catch error:{journal_open,{error,{need_repair,_}}} -> halt(0) end.'
cmp "$out/before" "$JOURNAL"

racket checks/check-mutations.rkt "$out"

# Side-by-side Erlang lowered from the residual (G1-11b): compiled warning-free,
# then replayed in a separate VM whose code path holds only the pe modules (the
# template-built ledger_ref.beam in $out is never on it) against the v1 and v2
# oracle corpora. Only the side-by-side checks (this replay and the pe C build
# above) consume $out/pe until the cutover (G1-12).
erlc -Werror -o "$out/pe" "$out/pe/ledger_ref.erl"
erlc -Werror -o "$out/v2/pe" "$out/v2/pe/ledger_ref_v2.erl"
OUT="$out" erl -noshell -pa "$out/pe" -pa "$out/v2/pe" -eval '
D=os:getenv("OUT"),
Replay=fun(M,Dir,Terms)->
 Beam=code:which(M), true=lists:prefix(filename:join(D,Dir),Beam),
 {ok,Cases}=file:consult(filename:join(D,Terms)),
 10000=length(Cases),
 lists:foreach(fun({B,F,E,From,To,A,Expected})->Expected=M:step(B,F,E,From,To,A) end,Cases),
 io:format("PASS pe ~s replay: 10000 oracle cases (~s)~n",[M,Beam]) end,
Replay(ledger_ref,"pe","oracle.terms"),
Replay(ledger_ref_v2,"v2/pe","v2-oracle/oracle.terms"),
halt().'

if [ "$golden" -ne 0 ]; then
  echo "FAIL golden pins (see GOLDEN FAIL above)" >&2
  exit 1
fi
