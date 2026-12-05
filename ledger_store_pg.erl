-module(ledger_store_pg).
-behaviour(ledger_store).
-export([open/1,commit/6,close/1]).
%% Tx(Fun) runs Fun(Query) in a transaction and returns only after commit.
%% Query(Sql,Params) returns {rows, Rows} or {updated, Count}, raises on error.
%% Rows are lists of tuples. A driver wrapper normalizes epgsql/pgo results.
open({Tx,Id,N}) when is_function(Tx,1), is_binary(Id) ->
    Z=erlang:make_tuple(N,0),
    {Epoch,B,F,R,S}=Tx(fun(Q)->
        {updated,_}=Q("INSERT INTO leases(ledger_id,epoch) VALUES($1,0) ON CONFLICT DO NOTHING",[Id]),
        {rows,[{Prior}]}=Q("SELECT epoch FROM leases WHERE ledger_id=$1 FOR UPDATE",[Id]),
        Next=Prior+1,
        {updated,1}=Q("UPDATE leases SET epoch=$2 WHERE ledger_id=$1",[Id,Next]),
        {Balances,Flags,Selected}=read_state(Q,Id,Z),
        {rows,Rows}=Q("SELECT cmd_id,receipt FROM ledger_events WHERE ledger_id=$1 AND cmd_id IS NOT NULL",[Id]),
        Receipts=maps:from_list([{Cmd,decode(Receipt)}||{Cmd,Receipt}<-Rows]),
        {Next,Balances,Flags,Receipts,Selected}
    end),
    {{Tx,Id,Epoch},B,F,R,S}.
read_state(Q,Id,Z) ->
    case Q("SELECT state,active_worker FROM ledger_state WHERE ledger_id=$1",[Id]) of
        {rows,[]}->{Z,Z,none};
        {rows,[{State,Selected}]}->
            {B,F}=decode(State),{B,F,decode(Selected)}
    end.
commit({Tx,Id,Epoch},Cmd,Event,{B,F,_}=Result,Receipts,Promotion) ->
    Tx(fun(Q)->
        case Q("SELECT epoch FROM leases WHERE ledger_id=$1 FOR UPDATE",[Id]) of
            {rows,[{Epoch}]} ->
                case check_receipt(Q,Id,Cmd,Event) of
                    absent ->
                        {_,_,Selected}=read_state(Q,Id,undefined),
                        NextS=case Promotion of none->Selected; _->Promotion end,
                        Next=ledger_store:remember(Cmd,Event,Result,Receipts),
                        {updated,1}=Q("INSERT INTO ledger_events(ledger_id,cmd_id,event,receipt) VALUES($1,$2,$3,$4)",
                                      [Id,nullable(Cmd),encode(Event),encode(ledger_wire:receipt(Event,Result))]),
                        {updated,1}=Q("INSERT INTO ledger_state(ledger_id,state,active_worker) VALUES($1,$2,$3) "
                                      "ON CONFLICT(ledger_id) DO UPDATE SET state=EXCLUDED.state,active_worker=EXCLUDED.active_worker",
                                      [Id,encode({B,F}),encode(NextS)]),
                        {ok,Next};
                    Error -> {error,Error}
                end;
            _ -> {error,stale_epoch}
        end
    end).
check_receipt(_,_,none,_) -> absent;
check_receipt(Q,Id,Cmd,Event) ->
    case Q("SELECT receipt FROM ledger_events WHERE ledger_id=$1 AND cmd_id=$2",[Id,Cmd]) of
        {rows,[]} -> absent;
        {rows,[{Bytes}]} ->
            Receipt=decode(Bytes),
            case ledger_wire:receipt(Event,element(tuple_size(Receipt),Receipt)) of
                Receipt -> duplicate_command;
                _ -> command_id_conflict
            end
    end.
nullable(none)->null;
nullable(Cmd)->Cmd.
encode(T)->term_to_binary(T).
decode(B)->binary_to_term(B,[safe]).
close(_) -> ok.
