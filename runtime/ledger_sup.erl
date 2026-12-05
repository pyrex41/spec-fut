-module(ledger_sup).
-behaviour(supervisor).
-export([start_link/1, start_link/2, start_link/3, init/1]).

start_link(Path) ->
    start_link(Path, filename:join(filename:basedir(user_data, "spec-fut"), "ledger.log")).

start_link(Path, {Mod, _} = Store) when is_atom(Mod) ->
    supervisor:start_link(?MODULE, {Path, Store});
start_link(Path, Journal) ->
    File = filename:absname(Journal),
    supervisor:start_link({global, {ledger_sup, File}}, ?MODULE, {Path, File}).

start_link(Path, Journal, N) ->
    File = filename:absname(Journal),
    supervisor:start_link({global, {ledger_sup, File}}, ?MODULE, {Path, {File, N}}).

init(Args) ->
    Child = {ledger,
             {gen_server, start_link, [ledger_ctl, Args, []]},
             transient, 5000, worker, [ledger_ctl]},
    {ok, {{one_for_one, 3, 10}, [Child]}}.
