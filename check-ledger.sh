#!/bin/sh
set -eu
. ./check-native.sh
racket store-schema.rkt > "$out/schema.sql"
cmp schema.sql "$out/schema.sql"
cc -std=c99 -Wall -Wextra -Werror -O0 -I"$out" worker_app.c platform_posix.c -o "$out/worker0"
cc -std=c99 -Wall -Wextra -Werror -O2 -I"$out" worker_app.c platform_posix.c -o "$out/worker2"
sanitized platform_posix.c -o "$out/worker-san"
cc -std=c99 -Wall -Wextra -Werror shadow-fault.c -o "$out/fault"
erlc -Werror -o "$out" ledger_wire.erl ledger_journal.erl ledger_store.erl
erlc -Werror -pa "$out" -o "$out" ledger_store_journal.erl ledger_store_sim.erl ledger_store_pg.erl
lfec -o "$out" "$out/ledger_rollout.lfe" "$out/ledger_ref.lfe" ledger_ctl.lfe ledger_sup.lfe
racket oracle.rkt > "$out/oracle.terms"
# Convert the concrete oracle terms {B,E,A,{Next,Frozen,Tag}} to worker frames.
awk -F '[{},]+' '{print $2,0,$3,$4}' "$out/oracle.terms" > "$out/san-input"
awk -F '[{},]+' '{print $5,$6,$7}' "$out/oracle.terms" > "$out/san-expected"
"$out/worker-san" < "$out/san-input" > "$out/san-results"
cmp "$out/san-expected" "$out/san-results"
OUT="$out" erl -noshell -pa "$out" -eval '
D=os:getenv("OUT"),
{ok,Sup}=ledger_sup:start_link(filename:join(D,"worker0"),filename:join(D,"ledger.log")),
[{ledger,P,worker,_}]=supervisor:which_children(Sup),
Runtime=fun(Pid)->{P0,S,Policy,B,F}=element(1,sys:get_state(Pid)),{P0,S,element(3,Policy),B,F} end,
Call=fun(E,A)->gen_server:call(P,{event,E,A}) end,
{10,0,0}=Call(0,10),
{Old,none,0,10,0}=Runtime(P),
{error,_}=gen_server:call(P,{upgrade,filename:join(D,"missing"),1}),
{Old,none,0,10,0}=Runtime(P),
Fault=filename:join(D,"fault"),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{Old,{Idle,_},1,10,0}=Runtime(P), {os_pid,IdlePid}=erlang:port_info(Idle,os_pid),
os:cmd("kill -KILL "++integer_to_list(IdlePid)),
WaitIdle=fun Wait(0)->error(dead_shadow); Wait(N)->
 case Runtime(P) of {Old,none,0,10,0}->ok; _->timer:sleep(10),Wait(N-1) end end,
ok=WaitIdle(500),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{11,0,0}=Call(0,1),{Old,none,0,11,0}=Runtime(P),
true=os:putenv("SHADOW_MISMATCH","1"),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{10,0,1}=Call(1,1),{Old,none,0,10,0}=Runtime(P),
shadowing=gen_server:call(P,{upgrade,filename:join(D,"worker2"),100}),
{ok,Cases}=file:consult(filename:join(D,"oracle.terms")),
10000=length(Cases),
Replay=fun(Rows)->lists:foreach(fun({B,E,A,Expected})->
 Expected=ledger_ref:step(B,0,E,A),Expected=Call(E,A)
 end,Rows) end,
{BeforePromotion,AtPromotion}=lists:split(99,Cases),
Replay(BeforePromotion), {Old,{Candidate,_},1,_,_}=Runtime(P),
Replay([hd(AtPromotion)]), {Candidate,none,0,_,_}=Runtime(P),
Replay(tl(AtPromotion)),
{New,none,0,Final,0}=Runtime(P),true=(New=/=Old),
{Final,0,-1}=Call(0,9223372036854775807),
{Final,1,2}=Call(2,0),{Final,1,-1}=Call(1,1),
Id = <<"restart-test">>,
ReceiptBal=Final+7, R={ReceiptBal,1,0}=gen_server:call(P,{event,Id,0,7}),
{NextBal,1,0}=Call(0,1), NextBal=ReceiptBal+1,
Mon=monitor(process,P), {os_pid,OsPid}=erlang:port_info(New,os_pid),
os:cmd("kill -KILL "++integer_to_list(OsPid)),
Down=list_to_existing_atom("DOWN"), receive {Down,Mon,process,P,_}->ok after 5000->error(no_restart) end,
Await=fun Retry(0)->error(no_child); Retry(N)->
 case supervisor:which_children(Sup) of
 [{ledger,Pid,worker,_}] when is_pid(Pid), Pid=/=P -> Pid;
 _ -> timer:sleep(10),Retry(N-1) end end,
Recovered=Await(500), R=gen_server:call(Recovered,{event,Id,0,7}),
command_id_conflict=gen_server:call(Recovered,{event,Id,0,1}),
{candidate,idle,0,candidate,100,100,equiv,v1}=element(3,element(1,sys:get_state(Recovered))),
{Restored,none,0,NextBal,1}=Runtime(Recovered),
Worker2=filename:join(D,"worker2"), {name,Worker2}=erlang:port_info(Restored,name),
io:format("PASS 10000 transitions, live promotion, overflow and frozen withdrawal~n"),halt().'

# An interrupted VM can leave disk_log marked unclean. Never repair the only
# copy implicitly: a short trailing fragment alone cannot prove what was lost.
export JOURNAL="$out/unclean"
erl -noshell -pa "$out" -eval '
{J,0,0,_,none}=ledger_journal:open(os:getenv("JOURNAL")),
ledger_journal:commit(J,<<"a">>,{0,1},{1,0,0},#{},none),
erlang:halt(0,[{flush,false}]).'
printf '\001\002' >> "$JOURNAL"
cp "$JOURNAL" "$out/before"
erl -noshell -pa "$out" -eval '
try ledger_journal:open(os:getenv("JOURNAL")) of _ -> halt(1)
catch error:{journal_open,{error,{need_repair,_}}} -> halt(0) end.'
cmp "$out/before" "$JOURNAL"

sh check-multi.sh
