-module(ledger_journal).
-export([open/1, commit/6, close/1]).

%% Single writer per ledger. A record contains both the new state and receipt.
open({Path,N}) when is_integer(N), N > 0 ->
    Initial = erlang:make_tuple(N,0),
    open_path(Path,{Initial,Initial,#{},none});
open(Path) -> open_path(Path,{0,0,#{},none}).
open_path(Path,InitialState) ->
    Name = {ledger_journal, filename:absname(Path)},
    ok = filelib:ensure_dir(Path),
    case disk_log:open([{name,Name},{file,Path},{type,halt},{format,internal},{repair,false}]) of
        {ok,Name} -> ok;
        Other -> error({journal_open,Other})
    end,
    {Balance,Frozen,Receipts,Selected} = recover(Name,start,InitialState),
    {Name,Balance,Frozen,Receipts,Selected}.

recover(Name,Cursor,State) ->
    case disk_log:chunk(Name,Cursor) of
        eof -> State;
        {error,Reason} -> error({journal_read,Reason});
        {Next,Records} -> recover(Name,Next,lists:foldl(fun apply_record/2,State,Records));
        Other -> error({invalid_journal_chunk,Other})
    end.

apply_record({promotion_v2,Path,K,v2,Record},{B,F,Receipts,_}) when is_integer(K), K > 0 ->
    apply_record(Record,{B,F,Receipts,{Path,K,v2}});
apply_record({promotion_v1,Path,{matched_v1,K,Record}},{B,F,Receipts,_}) when is_integer(K), K > 0 ->
    apply_record(Record,{B,F,Receipts,{Path,K}});
apply_record({promotion_v1,Path,Record},{B,F,Receipts,_}) ->
    apply_record(Record,{B,F,Receipts,Path});
apply_record({v1,Id,Event,Amount,{B,F,_}=Result},{_,_,Receipts,Selected}) ->
    {B,F,remember(Id,{Event,Amount},Result,Receipts),Selected};
apply_record({multi_v1,Id,Event,{B,F,_}=Result},{_,_,Receipts,Selected}) ->
    {B,F,remember(Id,Event,Result,Receipts),Selected}.

remember(none,_,_,Receipts) -> Receipts;
remember(Id,Event,R,Receipts) when is_binary(Id) -> Receipts#{Id => ledger_wire:receipt(Event,R)}.

commit(Name,Id,Input,Result,Receipts,Promotion) ->
    Event = case Input of
        {E,A} -> {v1,Id,E,A,Result};
        {_,_,_,_} -> {multi_v1,Id,Input,Result}
    end,
    Record = case Promotion of
        none -> Event;
        {Path,K,v2} when is_integer(K), K > 0 -> {promotion_v2,Path,K,v2,Event};
        {Path,K} when is_integer(K), K > 0 -> {promotion_v1,Path,{matched_v1,K,Event}};
        Path when is_list(Path); is_binary(Path) -> {promotion_v1,Path,Event}
    end,
    ok = disk_log:log(Name,Record),
    ok = disk_log:sync(Name),
    remember(Id,Input,Result,Receipts).

close(Name) -> disk_log:close(Name).
