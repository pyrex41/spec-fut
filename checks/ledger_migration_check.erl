-module(ledger_migration_check).
-export([run/1]).
run(D) ->
    V1=filename:join(D,"worker-san"), V2=filename:join(D,"worker-v2"),
    {ok,S}=ledger_sup:start_link(V1,filename:join(D,"migration.log"),4),
    [{ledger,P,worker,_}]=supervisor:which_children(S),
    Z={0,0,0,0},
    {{500,0,0,0},Z,0}=gen_server:call(P,{event,0,0,0,500}),
    shadowing=gen_server:call(P,{upgrade_migrate,V2,2}),
    {{350,150,0,0},Z,2}=gen_server:call(P,{event,2,0,1,150}),
    {_,_,{_,shadow,1,_,_,_,migrate,v1},_,_}=element(1,sys:get_state(P)),
    R={{200,300,0,0},Z,2}=gen_server:call(P,{event,<<"promotion">>,2,0,1,150}),
    {Active,none,{candidate,idle,0,candidate,2,2,migrate,v2},{200,300,0,0},Z}=element(1,sys:get_state(P)),
    {{200,300,0,0},Z,-1}=gen_server:call(P,{event,2,0,1,150}),
    {{150,350,0,0},Z,2}=gen_server:call(P,{event,2,0,1,50}),
    Mon=monitor(process,P),
    {os_pid,Pid}=erlang:port_info(Active,os_pid),
    os:cmd("kill -KILL "++integer_to_list(Pid)),
    receive {'DOWN',Mon,process,P,_}->ok after 5000->error(no_restart) end,
    Recovered=await(S,P,500),
    {Port,none,{candidate,idle,0,candidate,2,2,equiv,v2},{150,350,0,0},Z}=element(1,sys:get_state(Recovered)),
    {name,V2}=erlang:port_info(Port,name),
    R=gen_server:call(Recovered,{event,<<"promotion">>,2,0,1,150}),
    command_id_conflict=gen_server:call(Recovered,{event,<<"promotion">>,2,0,1,100}),
    {{150,350,0,0},Z,-1}=gen_server:call(Recovered,{event,2,0,1,150}),
    gen_server:stop(S),
    io:format("PASS behavior-changing migration and v2 crash recovery~n").
await(_,_,0)->error(no_child);
await(S,P,N)->
    case supervisor:which_children(S) of
        [{ledger,Q,worker,_}] when is_pid(Q), Q=/=P->Q;
        _->timer:sleep(10),await(S,P,N-1)
    end.
