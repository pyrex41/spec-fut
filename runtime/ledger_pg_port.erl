-module(ledger_pg_port).
-export([make_tx/2]).

%% Offline libpq port transaction runner conforming to ledger_store_pg's Tx(Fun) contract.
make_tx(PortBin, ConnInfo) ->
    fun(Fun) ->
        Port = open_port({spawn_executable, PortBin},
                         [{packet, 4}, binary, exit_status, {args, [ConnInfo]}]),
        try
            ok = rpc(Port, <<1>>),
            Result = Fun(fun(Sql, Params) -> query(Port, Sql, Params) end),
            ok = rpc(Port, <<2>>),
            Result
        catch
            Class:Reason:Stack ->
                catch rpc(Port, <<3>>),
                erlang:raise(Class, Reason, Stack)
        after
            catch port_close(Port)
        end
    end.

query(Port, Sql, Params) ->
    SqlBin = iolist_to_binary(Sql),
    EncodedParams = iolist_to_binary([encode_param(P) || P <- Params]),
    Packet = <<4, (byte_size(SqlBin)):32/big, SqlBin/binary,
               (length(Params)):32/big, EncodedParams/binary>>,
    rpc(Port, Packet).

encode_param(null) -> <<0>>;
encode_param(I) when is_integer(I) -> <<1, I:64/big-signed>>;
encode_param(B) when is_binary(B) -> <<2, (byte_size(B)):32/big, B/binary>>.

rpc(Port, Packet) ->
    port_command(Port, Packet),
    receive
        {Port, {data, Rsp}} -> decode_rsp(Rsp);
        {Port, {exit_status, Code}} -> error({pg_port_exit, Code})
    after 15000 ->
        error(pg_port_timeout)
    end.

decode_rsp(<<0>>) -> ok;
decode_rsp(<<1, Count:64/big-unsigned>>) -> {updated, Count};
decode_rsp(<<2, NRows:32/big, NCols:32/big, Rest/binary>>) ->
    {Rows, <<>>} = decode_rows(NRows, NCols, Rest, []),
    {rows, Rows};
decode_rsp(<<255, Len:32/big, Msg:Len/binary>>) ->
    error({pg_error, Msg}).

decode_rows(0, _NCols, Rest, Acc) ->
    {lists:reverse(Acc), Rest};
decode_rows(N, NCols, Bin, Acc) ->
    {Cols, Rest} = decode_cols(NCols, Bin, []),
    decode_rows(N - 1, NCols, Rest, [list_to_tuple(Cols) | Acc]).

decode_cols(0, Rest, Acc) ->
    {lists:reverse(Acc), Rest};
decode_cols(N, <<0, Rest/binary>>, Acc) ->
    decode_cols(N - 1, Rest, [null | Acc]);
decode_cols(N, <<1, Val:64/big-signed, Rest/binary>>, Acc) ->
    decode_cols(N - 1, Rest, [Val | Acc]);
decode_cols(N, <<2, Len:32/big, Bytes:Len/binary, Rest/binary>>, Acc) ->
    decode_cols(N - 1, Rest, [Bytes | Acc]).
