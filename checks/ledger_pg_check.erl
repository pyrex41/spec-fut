-module(ledger_pg_check).
-export([run/3]).

%% End-to-end live PostgreSQL qualification for ledger_ctl + ledger_store_pg:
%% 1. Atomic commits, idempotent retries, command_id_conflict.
%% 2. Live migration to v2 + SIGKILL crash recovery from real PostgreSQL.
%% 3. Real two-controller split-brain epoch-fencing via Postgres FOR UPDATE.
run(Dir, PgPortBin, ConnInfo) ->
    V1 = filename:join(Dir, "worker-san"),
    V2 = filename:join(Dir, "worker-v2"),
    Tx = ledger_pg_port:make_tx(PgPortBin, ConnInfo),
    Z = {0, 0, 0, 0},

    %% Part 1: Supervised controller + idempotency + live v2 promotion + SIGKILL crash recovery
    Ledger1 = <<"pg-ledger-migration">>,
    {ok, Sup} = ledger_sup:start_link(V1, {ledger_store_pg, {Tx, Ledger1, 4}}),
    [{ledger, P, worker, _}] = supervisor:which_children(Sup),

    R1 = {{500, 0, 0, 0}, Z, 0} = gen_server:call(P, {event, <<"dep1">>, 0, 0, 0, 500}),
    R1 = gen_server:call(P, {event, <<"dep1">>, 0, 0, 0, 500}),
    command_id_conflict = gen_server:call(P, {event, <<"dep1">>, 0, 0, 0, 499}),

    shadowing = gen_server:call(P, {upgrade_migrate, V2, 2}),
    {{350, 150, 0, 0}, Z, 2} = gen_server:call(P, {event, 2, 0, 1, 150}),
    RPromo = {{200, 300, 0, 0}, Z, 2} = gen_server:call(P, {event, <<"promo">>, 2, 0, 1, 150}),
    {Active, none, {candidate, idle, 0, candidate, 2, 2, migrate, v2}, {200, 300, 0, 0}, Z} =
        element(1, sys:get_state(P)),
    %% v2 transfer cap (<= 100) is active
    {{200, 300, 0, 0}, Z, -1} = gen_server:call(P, {event, 2, 0, 1, 150}),
    {{150, 350, 0, 0}, Z, 2} = gen_server:call(P, {event, 2, 0, 1, 50}),

    %% Kill active OS worker with SIGKILL and verify supervisor recovery from PostgreSQL
    Mon = monitor(process, P),
    {os_pid, OsPid} = erlang:port_info(Active, os_pid),
    os:cmd("kill -KILL " ++ integer_to_list(OsPid)),
    receive {'DOWN', Mon, process, P, _} -> ok after 5000 -> error(no_pg_restart) end,
    Recovered = await(Sup, P, 500),
    {Port, none, {candidate, idle, 0, candidate, 2, 2, equiv, v2}, {150, 350, 0, 0}, Z} =
        element(1, sys:get_state(Recovered)),
    {name, V2} = erlang:port_info(Port, name),
    RPromo = gen_server:call(Recovered, {event, <<"promo">>, 2, 0, 1, 150}),
    command_id_conflict = gen_server:call(Recovered, {event, <<"promo">>, 2, 0, 1, 100}),
    {{150, 350, 0, 0}, Z, -1} = gen_server:call(Recovered, {event, 2, 0, 1, 150}),
    gen_server:stop(Sup),

    %% Part 2: Real two-controller split-brain epoch fencing against PostgreSQL
    Ledger2 = <<"pg-ledger-fencing">>,
    Args2 = {V1, {ledger_store_pg, {Tx, Ledger2, 4}}},
    {ok, CtlA} = gen_server:start_link(ledger_ctl, Args2, []),
    RA = {{40, 0, 0, 0}, Z, 0} = gen_server:call(CtlA, {event, <<"a1">>, 0, 0, 0, 40}),
    %% Controller B acquires epoch 2 via Postgres SELECT ... FOR UPDATE + UPDATE
    {ok, CtlB} = gen_server:start_link(ledger_ctl, Args2, []),
    RA = gen_server:call(CtlB, {event, <<"a1">>, 0, 0, 0, 40}),
    %% Controller A (stale epoch 1) attempts to commit -> atomically fenced by Postgres!
    MonA = monitor(process, CtlA),
    {error, stale_epoch} = gen_server:call(CtlA, {event, <<"stale-a">>, 0, 0, 0, 999}),
    receive {'DOWN', MonA, process, CtlA, normal} -> ok after 5000 -> error(stale_controller_alive) end,
    %% Verify directly in PostgreSQL that zero stale writes committed and epoch == 2
    ok = Tx(fun(Q) ->
        {rows, [{2}]} = Q("SELECT epoch FROM leases WHERE ledger_id=$1", [Ledger2]),
        {rows, []} = Q("SELECT receipt FROM ledger_events WHERE ledger_id=$1 AND cmd_id=$2",
                       [Ledger2, <<"stale-a">>]),
        ok
    end),
    %% Controller B (epoch 2) continues committing cleanly
    RB = {{25, 15, 0, 0}, Z, 2} = gen_server:call(CtlB, {event, <<"b1">>, 2, 0, 1, 15}),
    command_id_conflict = gen_server:call(CtlB, {event, <<"a1">>, 0, 0, 0, 41}),
    gen_server:stop(CtlB),
    %% Controller C (epoch 3) recovers full committed state and receipts
    {ok, CtlC} = gen_server:start_link(ledger_ctl, Args2, []),
    RA = gen_server:call(CtlC, {event, <<"a1">>, 0, 0, 0, 40}),
    RB = gen_server:call(CtlC, {event, <<"b1">>, 2, 0, 1, 15}),
    {{26, 15, 0, 0}, Z, 0} = gen_server:call(CtlC, {event, <<"stale-a">>, 0, 0, 0, 1}),
    gen_server:stop(CtlC),

    io:format("PASS real PostgreSQL ledger_ctl durability, v2 SIGKILL recovery, and split-brain epoch fencing~n").

await(_, _, 0) -> error(no_child);
await(Sup, OldPid, N) ->
    case supervisor:which_children(Sup) of
        [{ledger, Q, worker, _}] when is_pid(Q), Q =/= OldPid -> Q;
        _ -> timer:sleep(10), await(Sup, OldPid, N - 1)
    end.
