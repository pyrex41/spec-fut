-module(ledger_rollout).
-export([new/1, step/2]).

new({Persisted, Evidence, Version}) ->
  {Persisted, idle, 0, Persisted, Evidence, Evidence, equiv, Version};
new({Persisted, Evidence}) ->
  {Persisted, idle, 0, Persisted, Evidence, Evidence, equiv, v1};
new(Persisted) ->
  {Persisted, idle, 0, Persisted, 0, 0, equiv, v1}.

step(S, {upgrade, equiv, K}) ->
  step(S, {upgrade, K});
step(S, {upgrade, migrate, K}) ->
  step(S, {upgrade_migrate, K});
step({Active, idle, _, Persisted, Evidence, _, _, Version}, {upgrade, K}) when (is_integer(K) andalso (K > 0)) ->
  {start_shadow, {Active, shadow, K, Persisted, Evidence, K, equiv, Version}};
step({Active, idle, _, Persisted, Evidence, _, _, Version}, {upgrade_migrate, K}) when (is_integer(K) andalso ((K > 0) andalso (Version =:= v1))) ->
  {start_shadow, {Active, shadow, K, Persisted, Evidence, K, migrate, Version}};
step({Active, shadow, Remaining, Persisted, Evidence, Threshold, Mode, Version}, shadow_match) when (Remaining > 1) ->
  {commit_event, {Active, shadow, (Remaining - 1), Persisted, Evidence, Threshold, Mode, Version}};
step({_, shadow, Remaining, _, _, Threshold, Mode, Version}, shadow_match) when ((Remaining =:= 1) andalso (Mode =:= equiv)) ->
  {commit_promote_and_close_old, {candidate, idle, 0, candidate, ((Threshold - Remaining) + 1), Threshold, Mode, Version}};
step({_, shadow, Remaining, _, _, Threshold, Mode, _}, shadow_match) when ((Remaining =:= 1) andalso (Mode =:= migrate)) ->
  {commit_promote_and_close_old, {candidate, idle, 0, candidate, ((Threshold - Remaining) + 1), Threshold, Mode, v2}};
step({Active, shadow, _, Persisted, Evidence, Threshold, _, Version}, shadow_mismatch) ->
  {close_shadow, {Active, idle, 0, Persisted, Evidence, Threshold, equiv, Version}};
step({Active, shadow, _, Persisted, Evidence, Threshold, _, Version}, shadow_exit) ->
  {close_shadow, {Active, idle, 0, Persisted, Evidence, Threshold, equiv, Version}};
step({_, _, _, Persisted, Evidence, _, _, Version}, active_crash_restart) ->
  {stop_active, {Persisted, idle, 0, Persisted, Evidence, Evidence, equiv, Version}};
step({Active, idle, Remaining, Persisted, Evidence, Threshold, Mode, Version}, event) ->
  {commit_event, {Active, idle, Remaining, Persisted, Evidence, Threshold, Mode, Version}};
step(S, _) ->
  {invalid, S}.
