-module(ledger_wire).
-export([encode/3,decode/2,reference/3,reference/4,migrate_v1_to_v2/2,receipt/2,valid_event/2]).
valid_event(B,Event) when is_tuple(Event) ->
    Arity=case is_tuple(B) of true->4; false->2 end,
    tuple_size(Event)=:=Arity andalso
    lists:all(fun(X)->is_integer(X) andalso X>=-9223372036854775808 andalso X=<9223372036854775807 end,
              tuple_to_list(Event));
valid_event(_,_) -> false.
encode(B,F,Event) when is_tuple(B), is_tuple(F) ->
    encode_values(tuple_to_list(B)++tuple_to_list(F)++tuple_to_list(Event));
encode(B,F,Event) ->
    encode_values([B,F|tuple_to_list(Event)]).
encode_values(Values) ->
    [lists:join(" ", [integer_to_list(X)||X<-Values]),"\n"].
decode(Line,B) ->
    Values=[binary_to_integer(X)||X<-binary:split(Line,<<" ">>,[global])],
    case is_tuple(B) of
        true ->
            N=tuple_size(B),
            {Bs,Rest}=lists:split(N,Values),
            {Fs,[Tag]}=lists:split(N,Rest),
            {list_to_tuple(Bs),list_to_tuple(Fs),Tag};
        false -> list_to_tuple(Values)
    end.
reference(B,F,{E,A}) -> ledger_ref:step(B,F,E,A);
reference(B,F,{E,From,To,A}) -> ledger_ref_multi:step(B,F,E,From,To,A).
reference(v1,B,F,Event) -> reference(B,F,Event);
reference(v2,B,F,{E,From,To,A}) -> ledger_ref_v2:step(B,F,E,From,To,A).
%% v2 preserves the account schema and changes transfer policy only.
migrate_v1_to_v2(B,F) when is_tuple(B), tuple_size(B)=:=tuple_size(F) -> {B,F}.
receipt({E,A},R) -> {E,A,R};
receipt(Event,R) -> {Event,R}.
