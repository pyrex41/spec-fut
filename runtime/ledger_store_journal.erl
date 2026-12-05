-module(ledger_store_journal).
-behaviour(ledger_store).
-export([open/1,commit/6,close/1]).
open(Arg) -> ledger_journal:open(Arg).
commit(H,Id,E,R,Receipts,Promotion) ->
    {ok,ledger_journal:commit(H,Id,E,R,Receipts,Promotion)}.
close(H) -> ledger_journal:close(H).
