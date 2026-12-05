-module(ledger_transport_proc).
-export([resolve/1, start/1, call/4, close/1, is_exit/2, on_shadow_exit/1]).

%% Pure OTP process-based worker transport for Lynx concurrent verification.
%% Replaces OS open_port/port_command with a monitored Erlang process so Lynx
%% can explore every process interleaving, exit signal, and timeout without OS I/O.

resolve(Spec) ->
    Spec.

start(Spec) ->
    spawn_monitor(fun() -> init_worker(Spec) end).

call({Pid, MonRef}, B, F, Event) ->
    Pid ! {worker_call, self(), MonRef, B, F, Event},
    receive
        {worker_reply, MonRef, Result} -> Result;
        {'DOWN', MonRef, process, Pid, Reason} -> {failed, Reason}
    after 1000 ->
        timeout
    end.

close({Pid, MonRef}) ->
    erlang:demonitor(MonRef, [flush]),
    Pid ! {worker_stop, MonRef},
    ok.

is_exit({'DOWN', MonRef, process, Pid, Reason}, {Pid, MonRef}) ->
    {true, Reason};
is_exit(_, _) ->
    false.

on_shadow_exit(_Reason) ->
    ok.

init_worker(crash_immediately) ->
    exit(kill);
init_worker(Spec) ->
    loop(Spec).

loop(Spec) ->
    receive
        {worker_stop, _Ref} ->
            ok;
        {worker_call, Caller, Ref, B, F, {E, From, To, A}} ->
            case Spec of
                v1 ->
                    Caller ! {worker_reply, Ref, ledger_ref:step(B, F, E, From, To, A)},
                    loop(Spec);
                v2 ->
                    Caller ! {worker_reply, Ref, ledger_ref_v2:step(B, F, E, From, To, A)},
                    loop(Spec);
                mismatch ->
                    Caller ! {worker_reply, Ref, {B, F, -7}},
                    loop(Spec);
                crash_on_call ->
                    exit(kill);
                timeout ->
                    loop(Spec)
            end
    end.
