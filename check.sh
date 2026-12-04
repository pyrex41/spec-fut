#!/bin/sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for suite in compiler.rkt protocol-rules.rkt layout.rkt; do
  raco test "$suite"
done
racket compiler.rkt ledger.json "$out" ledger-policy.rkt
for opt in 0 2; do
  cc -std=c99 -Wall -Wextra -Werror -O"$opt" -I"$out" worker.c -o "$out/worker$opt"
done
cc -std=c99 -Wall -Wextra -Werror shadow-fault.c -o "$out/fault"
erlc -Werror -o "$out" ledger_journal.erl
lfec -o "$out" "$out/ledger_ref.lfe" ledger_ctl.lfe ledger_sup.lfe
racket oracle.rkt > "$out/oracle.terms"
OUT="$out" erl -noshell -pa "$out" -eval '
D=os:getenv("OUT"),
{ok,Sup}=ledger_sup:start_link(filename:join(D,"worker0"),filename:join(D,"ledger.log")),
[{ledger,P,worker,_}]=supervisor:which_children(Sup),
Runtime=fun(Pid)->element(1,sys:get_state(Pid)) end,
Call=fun(E,A)->gen_server:call(P,{event,E,A}) end,
{10,0,0}=Call(0,10),
{Old,none,0,10,0}=Runtime(P),
Fault=filename:join(D,"fault"),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{11,0,0}=Call(0,1),{Old,none,0,11,0}=Runtime(P),
true=os:putenv("SHADOW_MISMATCH","1"),
shadowing=gen_server:call(P,{upgrade,Fault,1}),
{10,0,1}=Call(1,1),{Old,none,0,10,0}=Runtime(P),
shadowing=gen_server:call(P,{upgrade,filename:join(D,"worker2"),100}),
{ok,Cases}=file:consult(filename:join(D,"oracle.terms")),
10000=length(Cases),
lists:foreach(fun({B,E,A,Expected})->
 Expected=ledger_ref:step(B,0,E,A),Expected=Call(E,A)
 end,Cases),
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
{_,none,0,NextBal,1}=Runtime(Recovered),
io:format("PASS 10000 transitions, live promotion, overflow and frozen withdrawal~n"),halt().'
