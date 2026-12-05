-module(ledger_store_sim).
-behaviour(ledger_store).
-behaviour(gen_server).
-export([start_link/0,open/1,commit/6,close/1]).
-export([init/1,handle_call/3,handle_cast/2]).
start_link() -> gen_server:start_link(?MODULE,#{},[]).
open({Server,Id,N}) ->
    {Epoch,B,F,R,S}=gen_server:call(Server,{open,Id,N}),
    {{Server,Id,Epoch},B,F,R,S}.
commit({Server,Id,Epoch},Cmd,Event,Result,_Receipts,Promotion) ->
    gen_server:call(Server,{commit,Id,Epoch,Cmd,Event,Result,Promotion}).
close(_) -> ok.
init(State) -> {ok,State}.
handle_call({open,Id,N},_,State) ->
    Z=erlang:make_tuple(N,0),
    {Old,B,F,R,S}=maps:get(Id,State,{0,Z,Z,#{},none}),
    Next={Old+1,B,F,R,S},
    {reply,Next,State#{Id=>Next}};
handle_call({commit,Id,Epoch,Cmd,Event,{B,F,_}=Result,Promotion},_,State) ->
    case maps:get(Id,State) of
        {Epoch,_,_,R,S} ->
            case maps:find(Cmd,R) of
                {ok,Receipt} ->
                    case ledger_wire:receipt(Event,element(tuple_size(Receipt),Receipt)) of
                        Receipt -> {reply,{error,duplicate_command},State};
                        _ -> {reply,{error,command_id_conflict},State}
                    end;
                error ->
                    NextR=ledger_store:remember(Cmd,Event,Result,R),
                    NextS=case Promotion of none->S; _->Promotion end,
                    {reply,{ok,NextR},State#{Id=>{Epoch,B,F,NextR,NextS}}}
            end;
        _ -> {reply,{error,stale_epoch},State}
    end.
handle_cast(_,State) -> {noreply,State}.
