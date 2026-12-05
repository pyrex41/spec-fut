-module(ledger_transport_port).
-export([resolve/1, start/1, call/4, close/1, is_exit/2, on_shadow_exit/1]).

resolve(Path) ->
    filename:absname(Path).

start(Path) ->
    open_port({spawn_executable, Path}, [binary, {line, 4096}, exit_status]).

call(Port, B, F, Event) ->
    port_command(Port, ledger_wire:encode(B, F, Event)),
    receive
        {Port, {data, {eol, Line}}} -> ledger_wire:decode(Line, B);
        {Port, {exit_status, Code}} -> {failed, Code}
    after 1000 ->
        timeout
    end.

close(Port) ->
    try port_close(Port) of
        _ -> ok
    catch
        error:_ -> ok
    end.

is_exit({Port, {exit_status, Code}}, Handle) when Port =:= Handle ->
    {true, Code};
is_exit(_, _) ->
    false.

on_shadow_exit(Code) ->
    logger:notice("Shadow worker exited before promotion: ~p", [Code]).
