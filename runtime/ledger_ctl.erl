-module(ledger_ctl).
-behaviour(gen_server).
-export([init/1, handle_call/3, handle_info/2, handle_cast/2, terminate/2, code_change/3]).

shadow_result(Transport, Handle, B, F, Event) ->
    try Transport:call(Handle, B, F, Event)
    catch
        error:_ -> failed
    end.

init({Path, JournalPath, Transport}) when is_atom(Transport) ->
    {Log, B, F, Receipts, Selected} = ledger_store:open(JournalPath),
    Role = case Selected of
        none -> old;
        {_, Count, Version} -> {candidate, Count, Version};
        {_, Count} -> {candidate, Count};
        _ -> candidate
    end,
    {stop_active, Policy} = ledger_rollout:step(ledger_rollout:new(Role), active_crash_restart),
    Bin = case element(1, Policy) of
        old -> Path;
        candidate ->
            case Selected of
                {File, _, _} -> File;
                {File, _} -> File;
                File -> File
            end
    end,
    {ok, {{Transport:start(Bin), none, Policy, B, F}, Log, Receipts, Transport}};
init({Path, JournalPath}) ->
    init({Path, JournalPath, ledger_transport_port});
init(Path) ->
    init({Path, filename:join(filename:basedir(user_data, "spec-fut"), "ledger.log"), ledger_transport_port}).

handle_call({event, Id, E, From, To, A}, _Caller, State) when is_binary(Id) ->
    identified(Id, {E, From, To, A}, State);
handle_call({event, E, From, To, A}, _Caller, {Runtime, Log, Receipts, Transport}) ->
    apply_command(none, {E, From, To, A}, Runtime, Log, Receipts, Transport);
handle_call({Kind, _, _} = Msg, Caller, {Runtime, Log, Receipts, Transport})
  when Kind =:= upgrade; Kind =:= upgrade_migrate ->
    {reply, Reply, Next} = dispatch(Msg, Caller, Runtime, Transport),
    {reply, Reply, {Next, Log, Receipts, Transport}};
handle_call(_Msg, _Caller, State) ->
    {reply, invalid, State}.

identified(Id, Event, {Runtime, Log, Receipts, Transport} = State) ->
    case maps:find(Id, Receipts) of
        {ok, Receipt} ->
            Result = element(tuple_size(Receipt), Receipt),
            case Receipt =:= ledger_wire:receipt(Event, Result) of
                true -> {reply, Result, State};
                false -> {reply, command_id_conflict, State}
            end;
        error ->
            apply_command(Id, Event, Runtime, Log, Receipts, Transport)
    end.

apply_command(Id, Event, Runtime, Log, Receipts, Transport) ->
    case ledger_wire:valid_event(element(4, Runtime), Event) of
        false -> {reply, invalid, {Runtime, Log, Receipts, Transport}};
        true -> apply_valid_command(Id, Event, Runtime, Log, Receipts, Transport)
    end.

apply_valid_command(Id, Event, Runtime, Log, Receipts, Transport) ->
    case dispatch({execute, Event}, none, Runtime, Transport) of
        {promote, Result, Next, Path, Old} ->
            case ledger_store:commit(Log, Id, Event, Result, Receipts, promotion(Path, element(3, Next))) of
                {ok, Updated} ->
                    Transport:close(Old),
                    {reply, Result, {Next, Log, Updated, Transport}};
                {error, Reason} ->
                    {stop, normal, {error, Reason}, {Runtime, Log, Receipts, Transport}}
            end;
        {reply, Result, Next} ->
            case ledger_store:commit(Log, Id, Event, Result, Receipts, none) of
                {ok, Updated} ->
                    {reply, Result, {Next, Log, Updated, Transport}};
                {error, Reason} ->
                    {stop, normal, {error, Reason}, {Runtime, Log, Receipts, Transport}}
            end;
        {stop, Reason, Reply, Next} ->
            {stop, Reason, Reply, {Next, Log, Receipts, Transport}}
    end.

promotion(Path, Policy) ->
    case element(8, Policy) of
        v2 -> {Path, element(5, Policy), v2};
        v1 -> {Path, element(5, Policy)}
    end.

start_upgrade(Path, Signal, {P, _Shadow, Policy, B, F} = Runtime, Transport) ->
    case ledger_rollout:step(Policy, Signal) of
        {start_shadow, Next} ->
            try
                Resolved = Transport:resolve(Path),
                Handle = Transport:start(Resolved),
                {reply, shadowing, {P, {Handle, Resolved}, Next, B, F}}
            catch
                error:Reason -> {reply, {error, Reason}, Runtime}
            end;
        {invalid, _} ->
            {reply, invalid, Runtime}
    end.

dispatch({upgrade, Path, N}, _Caller, Runtime, Transport) ->
    start_upgrade(Path, {upgrade, equiv, N}, Runtime, Transport);
dispatch({upgrade_migrate, Path, N}, _Caller, Runtime, Transport) ->
    start_upgrade(Path, {upgrade, migrate, N}, Runtime, Transport);
dispatch({execute, Event}, _Caller, {P, Shadow, Policy, B, F} = Runtime, Transport) ->
    Ref = ledger_wire:reference(element(8, Policy), B, F, Event),
    case Ref =:= Transport:call(P, B, F, Event) of
        false ->
            case crash_action(Policy) of
                stop_active -> {stop, active_divergence, failed, Runtime}
            end;
        true ->
            {NB, NF, _} = Ref,
            Signal = case Shadow of
                none -> event;
                {Candidate, _} ->
                    case shadow_match(Transport, Candidate, B, F, Event, Policy, Ref) of
                        true -> shadow_match;
                        false -> shadow_mismatch
                    end
            end,
            case ledger_rollout:step(Policy, Signal) of
                {commit_event, Next} ->
                    {reply, Ref, {P, Shadow, Next, NB, NF}};
                {close_shadow, Next} ->
                    Transport:close(element(1, Shadow)),
                    {reply, Ref, {P, none, Next, NB, NF}};
                {commit_promote_and_close_old, Next} ->
                    {promote, Ref, {element(1, Shadow), none, Next, NB, NF}, element(2, Shadow), P}
            end
    end;
dispatch(_Msg, _Caller, Runtime, _Transport) ->
    {reply, invalid, Runtime}.

shadow_match(Transport, Candidate, B, F, Event, Policy, Ref) ->
    case element(7, Policy) of
        migrate ->
            {MB, MF} = ledger_wire:migrate_v1_to_v2(B, F),
            Expected = ledger_wire:reference(v2, MB, MF, Event),
            Expected =:= shadow_result(Transport, Candidate, MB, MF, Event);
        equiv ->
            Ref =:= shadow_result(Transport, Candidate, B, F, Event)
    end.

crash_action(Policy) ->
    {Command, _} = ledger_rollout:step(Policy, active_crash_restart),
    Command.

handle_info(Msg, {{Active, Shadow, Policy, B, F}, Log, Receipts, Transport} = State) ->
    case Transport:is_exit(Msg, Active) of
        {true, _} ->
            case crash_action(Policy) of
                stop_active -> {stop, active_exit, State}
            end;
        false ->
            case Shadow of
                {Candidate, _} ->
                    case Transport:is_exit(Msg, Candidate) of
                        {true, Code} ->
                            Transport:on_shadow_exit(Code),
                            {close_shadow, Next} = ledger_rollout:step(Policy, shadow_exit),
                            {noreply, {{Active, none, Next, B, F}, Log, Receipts, Transport}};
                        false ->
                            {noreply, State}
                    end;
                none ->
                    {noreply, State}
            end
    end.

handle_cast(_Msg, State) ->
    {noreply, State}.

terminate(_Reason, {{P, Shadow, _, _, _}, Log, _, Transport}) ->
    Transport:close(P),
    case Shadow of
        {Candidate, _} -> Transport:close(Candidate);
        _ -> ok
    end,
    ledger_store:close(Log).

code_change(_OldVsn, State, _Extra) ->
    {ok, State}.
