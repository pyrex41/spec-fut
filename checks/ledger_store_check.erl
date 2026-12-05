-module(ledger_store_check).
-export([run/1]).
run(Worker) ->
    {ok,Server}=ledger_store_sim:start_link(),
    Args={Worker,{ledger_store_sim,{Server,ledger,4}}},
    {ok,A}=gen_server:start_link(ledger_ctl,Args,[]),
    Receipt=gen_server:call(A,{event,<<"first">>,0,0,0,9}),
    {{9,0,0,0},{0,0,0,0},0}=Receipt,
    {ok,B}=gen_server:start_link(ledger_ctl,Args,[]),
    Receipt=gen_server:call(B,{event,<<"first">>,0,0,0,9}),
    M=monitor(process,A),
    {error,stale_epoch}=gen_server:call(A,{event,<<"stale">>,0,0,0,7}),
    receive {'DOWN',M,process,A,normal}->ok after 5000->error(stale_controller_alive) end,
    {{5,4,0,0},{0,0,0,0},2}=gen_server:call(B,{event,<<"transfer">>,2,0,1,4}),
    command_id_conflict=gen_server:call(B,{event,<<"first">>,0,0,0,8}),
    gen_server:stop(B),
    {ok,C}=gen_server:start_link(ledger_ctl,Args,[]),
    Receipt=gen_server:call(C,{event,<<"first">>,0,0,0,9}),
    {{5,4,0,0},{0,0,0,0},2}=gen_server:call(C,{event,<<"transfer">>,2,0,1,4}),
    {{6,4,0,0},{0,0,0,0},0}=gen_server:call(C,{event,<<"stale">>,0,0,0,1}),
    gen_server:stop(C),
    pg_conformance(),
    io:format("PASS stale epoch rejected, controller stopped, durable receipts, PostgreSQL callback conformance~n").
%% Transaction runner exercising the exact parameterized SQL contract.
%% Staging is committed only after the callback returns.
tx(F) ->
    Original=case get(db) of undefined->#{}; X->X end,
    put(staged,Original),
    Result=F(fun query/2),
    put(db,erase(staged)),
    Result.
query("INSERT INTO leases"++_,[Id]) ->
    M=get(staged), Key={epoch,Id},
    case maps:is_key(Key,M) of true->{updated,0}; false->put(staged,M#{Key=>0}),{updated,1} end;
query("SELECT epoch FROM leases WHERE ledger_id=$1 FOR UPDATE",[Id]) ->
    {rows,[{maps:get({epoch,Id},get(staged))}]};
query("UPDATE leases SET epoch=$2 WHERE ledger_id=$1",[Id,E]) ->
    update({epoch,Id},E);
query("SELECT state,active_worker"++_,[Id]) ->
    case maps:find({state,Id},get(staged)) of {ok,Row}->{rows,[Row]};error->{rows,[]} end;
query("SELECT cmd_id,receipt"++_,[Id]) ->
    {rows,[{Cmd,R}||{{receipt,L,Cmd},R}<-maps:to_list(get(staged)),L=:=Id,Cmd=/=null]};
query("SELECT receipt FROM ledger_events"++_,[Id,Cmd]) ->
    case maps:find({receipt,Id,Cmd},get(staged)) of {ok,R}->{rows,[{R}]};error->{rows,[]} end;
query("INSERT INTO ledger_events"++_,[Id,Cmd,_Event,R]) -> update({receipt,Id,Cmd},R);
query("INSERT INTO ledger_state"++_,[Id,B,S]) -> update({state,Id},{B,S}).
update(Key,V)->put(staged,(get(staged))#{Key=>V}),{updated,1}.
pg_conformance() ->
    Tx=fun tx/1,
    {H1,Z,Z,#{},none}=ledger_store_pg:open({Tx,<<"ledger">>,4}),
    R={{3,0,0,0},Z,0},
    {ok,Receipts}=ledger_store_pg:commit(H1,<<"x">>,{0,0,0,3},R,#{},none),
    {H2,{3,0,0,0},Z,Receipts,none}=ledger_store_pg:open({Tx,<<"ledger">>,4}),
    Before=get(db),
    {error,stale_epoch}=ledger_store_pg:commit(H1,<<"y">>,{0,0,0,3},R,Receipts,none),
    Before=get(db),
    {error,command_id_conflict}=ledger_store_pg:commit(H2,<<"x">>,{0,0,0,4},R,Receipts,none),
    Before=get(db),
    {ok,Receipts}=ledger_store_pg:commit(H2,none,{0,0,0,3},R,Receipts,{worker,3,v2}),
    {_,{3,0,0,0},Z,Receipts,{worker,3,v2}}=ledger_store_pg:open({Tx,<<"ledger">>,4}),
    ok.
