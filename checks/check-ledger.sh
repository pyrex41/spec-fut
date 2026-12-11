#!/bin/sh
set -eu
. ./checks/check-native.sh
racket compiler/store-schema.rkt > "$out/schema.sql"
cmp generated/schema.sql "$out/schema.sql"

mkdir -p "$out/v2"
racket compiler/compiler.rkt --module ledger_ref_v2 specs/ledger-v2.json "$out/v2" specs/ledger-policy.rkt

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
# (worker cmp, Erlang replay, literal asserts) still run and report. Since the
# cutover (G1-12) the emitted C/Erlang are lowerings of the residual, and these
# oracle pins and the DST digest (check-dst.sh) are the drift guard; the
# old-pipeline emitted-artifact pin (emit-old.sha256) is retired.
golden=0
sh checks/check-golden.sh files checks/golden/ledger-v1.sha256 "$out" || golden=1
mkdir -p "$out/v2-oracle"
racket checks/oracle.rkt specs/ledger-v2.json "$out/v2-oracle"
sh checks/check-golden.sh files checks/golden/ledger-v2.sha256 "$out/v2-oracle" || golden=1

# G2-18 (G2-DESIGN §9): the ledger re-expressed in the K-IR v2 language,
# specs/ledger.k2.json and ledger-v2.k2.json (types, per-field len, an enum_open
# selector). Acceptance 1: their oracle outputs equal the same goldens.
# Acceptance 4: they compile to the same kernel.c, kir_abi.h, .erl and .rir as
# the original specs (the compile also writes the erased <mod>.kir.json).
for spec in ledger ledger-v2; do
  mod=ledger_ref g=ledger-v1 first="$out"
  [ "$spec" = ledger-v2 ] && mod=ledger_ref_v2 g=ledger-v2 first="$out/v2"
  mkdir -p "$out/k2-$spec" "$out/k2-oracle-$spec"
  racket checks/oracle.rkt "specs/$spec.k2.json" "$out/k2-oracle-$spec"
  sh checks/check-golden.sh files "checks/golden/$g.sha256" "$out/k2-oracle-$spec" || golden=1
  racket compiler/compiler.rkt --module "$mod" "specs/$spec.k2.json" "$out/k2-$spec" specs/ledger-policy.rkt
  [ -s "$out/k2-$spec/$mod.kir.json" ] || { echo "FAIL k2 $spec: no erased $mod.kir.json" >&2; exit 1; }
  for f in kernel.c kir_abi.h "$mod.erl" "$mod.rir"; do
    cmp "$first/$f" "$out/k2-$spec/$f" || { echo "FAIL k2 $spec: $f differs from specs/$spec.json's" >&2; exit 1; }
  done
  echo "PASS k2 $spec: specs/$spec.k2.json compiles to the same kernel.c, kir_abi.h, $mod.erl and $mod.rir"
done

# The workers built from the residual's kernel.c answer the oracle corpora, v1
# and v2, at -O0 and -O2 under UBSan. The cmp is the catcher; the exit code is
# checked after it (a lowering bug in the validator would otherwise stop the
# script before the cmp reports).
for opt in -O0 -O2; do
  cc -std=c99 -Wall -Wextra -Werror "$opt" -fsanitize="$sanitizers" -fno-sanitize-recover=all \
    -fno-omit-frame-pointer -I"$out" -Iworker worker/worker_app.c worker/platform_posix.c \
    -o "$out/worker-ubsan$opt"
  cc -std=c99 -Wall -Wextra -Werror "$opt" -fsanitize="$sanitizers" -fno-sanitize-recover=all \
    -fno-omit-frame-pointer -I"$out/v2" -Iworker worker/worker_app.c worker/platform_posix.c \
    -o "$out/worker-ubsan-v2$opt"
done
for w in worker-san worker-ubsan-O0 worker-ubsan-O2; do
  rc=0
  "$out/$w" < "$out/oracle-input" > "$out/oracle-results-$w" || rc=$?
  cmp "$out/oracle-expected" "$out/oracle-results-$w"
  [ "$rc" -eq 0 ]
done
for w in worker-v2 worker-ubsan-v2-O0 worker-ubsan-v2-O2; do
  rc=0
  "$out/$w" < "$out/v2-oracle/oracle-input" > "$out/v2-oracle/oracle-results-$w" || rc=$?
  cmp "$out/v2-oracle/oracle-expected" "$out/v2-oracle/oracle-results-$w"
  [ "$rc" -eq 0 ]
done

# Every kernel.c symbol is static: the worker object's only defined global is
# worker_app, and the v2 object built with check-dst.sh's renames
# (-Dworker_app=worker_app_v2 -Dstep=step_v2) has only worker_app_v2.
# Defined global symbols of an object, one per line (Darwin's leading _ stripped).
globals() { ${NM:-nm} -g "$1" | awk 'NF >= 3 && $2 ~ /^[A-TV-Z]$/ { print $3 }' | sed 's/^_//'; }
cc -std=c99 -Wall -Wextra -Werror -O2 -I"$out" -Iworker -c worker/worker_app.c -o "$out/app.o"
cc -std=c99 -Wall -Wextra -Werror -O2 -Dworker_app=worker_app_v2 -Dstep=step_v2 -I"$out/v2" -Iworker \
  -c worker/worker_app.c -o "$out/app-v2.o"
for pair in "app.o worker_app" "app-v2.o worker_app_v2"; do
  set -- $pair
  got=$(globals "$out/$1")
  [ "$got" = "$2" ] || { echo "FAIL $1 global symbols: '$got' (want only $2)" >&2; exit 1; }
done
echo "PASS residual workers = oracle-expected (v1, v2) at -O0 and -O2 (UBSan), only worker_app global"

# Determinism (G1-12): two more compiles of each spec into fresh directories
# must give the same file set and the same bytes as the compile above, for every
# artifact except evidence/tv-time.json (wall-clock timing). Run before
# check-mutations.rkt, which compiles into $out.
files_of() { (cd "$1" && find . -type f ! -path ./evidence/tv-time.json | LC_ALL=C sort); }
sha_of() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
for spec in ledger ledger-v2; do
  mod=ledger_ref; [ "$spec" = ledger-v2 ] && mod=ledger_ref_v2
  for k in 1 2; do
    mkdir -p "$out/det-$spec-$k"
    racket compiler/compiler.rkt --module "$mod" "specs/$spec.json" "$out/det-$spec-$k" specs/ledger-policy.rkt
  done
  ref=$(files_of "$out/det-$spec-1")
  [ -n "$ref" ] || { echo "FAIL determinism $spec: no artifacts" >&2; exit 1; }
  [ "$(files_of "$out/det-$spec-2")" = "$ref" ] || { echo "FAIL determinism $spec: file sets differ" >&2; exit 1; }
  if [ "$spec" = ledger ]; then first="$out"; else first="$out/v2"; fi
  for f in $ref; do
    a=$(sha_of "$out/det-$spec-1/$f") b=$(sha_of "$out/det-$spec-2/$f") c=$(sha_of "$first/$f")
    [ "$a" = "$b" ] && [ "$a" = "$c" ] || { echo "FAIL determinism $spec: $f differs ($a $b $c)" >&2; exit 1; }
  done
  echo "PASS determinism $spec: $(printf '%s\n' "$ref" | wc -l | tr -d ' ') artifacts byte-identical across three compiles"
done
rm -rf "$out"/det-*

# The cell count comes from the generated module's abi/0 (G1-14), not a literal:
# the first input entry is the first state field's word count.
OUT="$out" erl -noshell -pa "$out" -eval '
D=os:getenv("OUT"),
#{in:=[Cells|_]}=ledger_ref:abi(),
{ok,Sup}=ledger_sup:start_link(filename:join(D,"worker0"),filename:join(D,"ledger.log"),Cells),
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
%% F6 (G2-10): step/N is applied with N read from abi/0, not a literal arity.
%% An oracle.terms row is the N step arguments followed by the expected result.
Mod=ledger_ref, Arity=length(maps:get(in,Mod:abi())),
true=erlang:function_exported(Mod,step,Arity),
Split=fun(Row)->L=tuple_to_list(Row),{Args,[Exp]}=lists:split(Arity,L),{Args,Exp} end,
%% The runtime holds the two state fields itself; its event carries the rest.
Replay=fun(Rows)->lists:foreach(fun(Row)->{Args,Expected}=Split(Row),[_B,_F|Event]=Args,
 Expected=erlang:apply(Mod,step,Args),Expected=erlang:apply(Call,Event)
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
#{in:=[Cells|_]}=ledger_ref:abi(),
{J,{0,0,0,0},{0,0,0,0},_,none}=ledger_journal:open({os:getenv("JOURNAL"),Cells}),
ledger_journal:commit(J,<<"a">>,{0,0,0,1},{{1,0,0,0},{0,0,0,0},0},#{},none),
erlang:halt(0,[{flush,false}]).'
printf '\001\002' >> "$JOURNAL"
cp "$JOURNAL" "$out/before"
erl -noshell -pa "$out" -eval '
#{in:=[Cells|_]}=ledger_ref:abi(),
try ledger_journal:open({os:getenv("JOURNAL"),Cells}) of _ -> halt(1)
catch error:{journal_open,{error,{need_repair,_}}} -> halt(0) end.'
cmp "$out/before" "$JOURNAL"

racket checks/check-mutations.rkt "$out"

# The v2 Erlang module (compiled into $out with the runtime above) replays the
# v2 oracle corpus; the v1 module replays the v1 corpus inside the VM above.
OUT="$out" erl -noshell -pa "$out" -eval '
D=os:getenv("OUT"),
{ok,Cases}=file:consult(filename:join(D,"v2-oracle/oracle.terms")),
10000=length(Cases),
%% F6 (G2-10): arity from abi/0; a row is the step arguments, then the result.
Mod=ledger_ref_v2, Arity=length(maps:get(in,Mod:abi())),
true=erlang:function_exported(Mod,step,Arity),
lists:foreach(fun(Row)->{Args,[Expected]}=lists:split(Arity,tuple_to_list(Row)),
 Expected=erlang:apply(Mod,step,Args) end,Cases),
io:format("PASS ledger_ref_v2 replay: 10000 v2 oracle cases~n"),
halt().'

if [ "$golden" -ne 0 ]; then
  echo "FAIL golden pins (see GOLDEN FAIL above)" >&2
  exit 1
fi
