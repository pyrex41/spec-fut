-module(ledger_journal).
-export([open/1, commit/5, close/1]).

%% Single writer per ledger. A record contains both the new state and receipt.
open(Path) ->
    Name = {ledger_journal, filename:absname(Path)},
    ok = filelib:ensure_dir(Path),
    case disk_log:open([{name,Name},{file,Path},{type,halt},{format,internal}]) of
        {ok,Name} -> ok;
        {repaired,Name,{recovered,_},{badbytes,0}} -> ok;
        Other -> error({journal_open,Other})
    end,
    {Balance,Frozen,Receipts} = recover(Name,start,{0,0,#{}}),
    {Name,Balance,Frozen,Receipts}.

recover(Name,Cursor,State) ->
    case disk_log:chunk(Name,Cursor) of
        eof -> State;
        {error,Reason} -> error({journal_read,Reason});
        {Next,Records} -> recover(Name,Next,lists:foldl(fun apply_record/2,State,Records));
        Other -> error({invalid_journal_chunk,Other})
    end.

apply_record({v1,Id,Event,Amount,{B,F,_}=Result},{_,_,Receipts}) ->
    {B,F,remember(Id,Event,Amount,Result,Receipts)}.

remember(none,_,_,_,Receipts) -> Receipts;
remember(Id,E,A,R,Receipts) when is_binary(Id) -> Receipts#{Id => {E,A,R}}.

commit(Name,Id,{E,A},Result,Receipts) ->
    ok = disk_log:log(Name,{v1,Id,E,A,Result}),
    ok = disk_log:sync(Name),
    remember(Id,E,A,Result,Receipts).

close(Name) -> disk_log:close(Name).
