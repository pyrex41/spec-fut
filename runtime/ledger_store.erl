-module(ledger_store).
-export([open/1,commit/6,close/1,remember/4]).
-callback open(term()) -> {term(),term(),term(),map(),term()}.
-callback commit(term(),term(),tuple(),tuple(),map(),term()) -> {ok,map()} | {error,term()}.
-callback close(term()) -> term().

open({Mod,Arg}) when is_atom(Mod) ->
    {H,B,F,R,S}=Mod:open(Arg),
    {{Mod,H},B,F,R,S};
open(Arg) -> open({ledger_store_journal,Arg}).
commit({Mod,H},Id,E,R,Receipts,Promotion) ->
    Mod:commit(H,Id,E,R,Receipts,Promotion).
close({Mod,H}) -> Mod:close(H).
remember(none,_,_,Receipts) -> Receipts;
remember(Id,Event,R,Receipts) when is_binary(Id) ->
    Receipts#{Id => ledger_wire:receipt(Event,R)}.
