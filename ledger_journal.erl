-module(ledger_journal).
-export([open/1, commit/6, close/1]).

%% Single writer per ledger. A record contains both the new state and receipt.
open(Path) ->
    Name = {ledger_journal, filename:absname(Path)},
    ok = filelib:ensure_dir(Path),
    case disk_log:open([{name,Name},{file,Path},{type,halt},{format,internal},{repair,false}]) of
        {ok,Name} -> ok;
        Other -> error({journal_open,Other})
    end,
    {Balance,Frozen,Receipts,Selected} = recover(Name,start,{0,0,#{},none}),
    {Name,Balance,Frozen,Receipts,Selected}.

recover(Name,Cursor,State) ->
    case disk_log:chunk(Name,Cursor) of
        eof -> State;
        {error,Reason} -> error({journal_read,Reason});
        {Next,Records} -> recover(Name,Next,lists:foldl(fun apply_record/2,State,Records));
        Other -> error({invalid_journal_chunk,Other})
    end.

apply_record({promotion_v1,Path,{matched_v1,K,Record}},{B,F,Receipts,_}) when is_integer(K), K > 0 ->
    apply_record(Record,{B,F,Receipts,{Path,K}});
apply_record({promotion_v1,Path,Record},{B,F,Receipts,_}) ->
    apply_record(Record,{B,F,Receipts,Path});
apply_record({v1,Id,Event,Amount,{B,F,_}=Result},{_,_,Receipts,Selected}) ->
    {B,F,remember(Id,Event,Amount,Result,Receipts),Selected}.

remember(none,_,_,_,Receipts) -> Receipts;
remember(Id,E,A,R,Receipts) when is_binary(Id) -> Receipts#{Id => {E,A,R}}.

commit(Name,Id,{E,A},Result,Receipts,Promotion) ->
    Event = {v1,Id,E,A,Result},
    Record = case Promotion of
        none -> Event;
        {Path,K} when is_integer(K), K > 0 -> {promotion_v1,Path,{matched_v1,K,Event}};
        Path when is_list(Path); is_binary(Path) -> {promotion_v1,Path,Event}
    end,
    ok = disk_log:log(Name,Record),
    ok = disk_log:sync(Name),
    remember(Id,E,A,Result,Receipts).

close(Name) -> disk_log:close(Name).
