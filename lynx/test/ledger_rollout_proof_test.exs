defmodule LedgerRolloutProofTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @doc false
  def valid_role?(r), do: r === :old or r === :candidate

  @doc false
  def valid_phase?(p), do: p === :idle or p === :shadow

  @doc false
  def valid_mode?(m), do: m === :equiv or m === :migrate

  @doc false
  def valid_version?(v), do: v === :v1 or v === :v2

  @doc false
  def valid_state?({active, phase, remaining, persisted, evidence, threshold, mode, version}) do
    valid_role?(active) and
      valid_phase?(phase) and
      is_integer(remaining) and remaining >= 0 and
      valid_role?(persisted) and
      is_integer(evidence) and evidence >= 0 and
      is_integer(threshold) and threshold >= 0 and
      valid_mode?(mode) and
      valid_version?(version) and
      (if phase === :shadow, do: remaining >= 1 and remaining <= threshold and threshold > 0, else: remaining === 0) and
      (if persisted === :old, do: active === :old, else: true) and
      (if active === :candidate, do: persisted === :candidate, else: true)
  end

  def valid_state?(_), do: false

  @doc false
  def valid_signal?({:upgrade, k}), do: is_integer(k) and k > 0
  def valid_signal?({:upgrade_migrate, k}), do: is_integer(k) and k > 0
  def valid_signal?(:shadow_match), do: true
  def valid_signal?(:shadow_mismatch), do: true
  def valid_signal?(:shadow_exit), do: true
  def valid_signal?(:active_crash_restart), do: true
  def valid_signal?(:event), do: true
  def valid_signal?(_), do: false

  @doc false
  def valid_cmd?(c) do
    c === :start_shadow or
      c === :commit_event or
      c === :commit_promote_and_close_old or
      c === :close_shadow or
      c === :stop_active or
      c === :invalid
  end

  laws "ledger_rollout unbounded K > 0 invariants" do
    # Law 1 — Totality: step/2 returns {Cmd, NextState} without raising for every valid state & signal.
    law step_total(state, signal),
      requires: valid_state?(state) and valid_signal?(signal),
      expects:
        (case :ledger_rollout.step(state, signal) do
           {cmd, next} -> valid_cmd?(cmd) and is_tuple(next) and tuple_size(next) === 8
           _ -> false
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 2 — No Early Promotion (for all arbitrary K > 0):
    # From shadow phase with Remaining > 1, shadow_match NEVER promotes and NEVER sets Active = candidate.
    law no_early_promotion(active, remaining, persisted, evidence, threshold, mode, version),
      requires:
        valid_state?({active, :shadow, remaining, persisted, evidence, threshold, mode, version}) and
          remaining > 1,
      expects:
        (case :ledger_rollout.step(
                {active, :shadow, remaining, persisted, evidence, threshold, mode, version},
                :shadow_match
              ) do
           {cmd, {next_active, :shadow, next_rem, next_persisted, _, _, _, _}} ->
             cmd === :commit_event and
               next_rem === remaining - 1 and
               next_active === active and
               next_persisted === persisted and
               (if persisted === :old, do: next_active !== :candidate, else: true)

           _ ->
             false
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 3 — Exact Promotion Evidence (for all arbitrary K > 0):
    # Whenever step(State, Signal) returns {commit_promote_and_close_old, Next},
    # Evidence == Threshold (> 0), Active == candidate, Persisted == candidate, Phase == idle.
    law exact_promotion_evidence(state, signal),
      requires: valid_state?(state) and valid_signal?(signal),
      expects:
        (case :ledger_rollout.step(state, signal) do
           {:commit_promote_and_close_old,
            {next_active, next_phase, next_rem, next_persisted, next_evidence, next_threshold, _, _}} ->
             next_active === :candidate and
               next_persisted === :candidate and
               next_phase === :idle and
               next_rem === 0 and
               next_threshold > 0 and
               next_evidence === next_threshold

           _ ->
             true
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 4 — Monotonic v2 & Persisted Worker (No Silent Downgrade):
    # Once Active = candidate, Persisted = candidate, Version = v2, EVERY signal preserves all three.
    law monotonic_v2_and_persisted(phase, remaining, evidence, threshold, mode, signal),
      requires:
        valid_state?({:candidate, phase, remaining, :candidate, evidence, threshold, mode, :v2}) and
          valid_signal?(signal),
      expects:
        (case :ledger_rollout.step(
                {:candidate, phase, remaining, :candidate, evidence, threshold, mode, :v2},
                signal
              ) do
           {_, {next_active, _, _, next_persisted, _, _, _, next_version}} ->
             next_active === :candidate and
               next_persisted === :candidate and
               next_version === :v2

           _ ->
             false
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 5 — Abort Safety:
    # shadow_mismatch and shadow_exit from shadow phase always return {close_shadow, Next}
    # with Phase = idle, Remaining = 0, and Active, Persisted, Version unchanged.
    law abort_safety(active, remaining, persisted, evidence, threshold, mode, version, signal),
      requires:
        valid_state?({active, :shadow, remaining, persisted, evidence, threshold, mode, version}) and
          (signal === :shadow_mismatch or signal === :shadow_exit),
      expects:
        (case :ledger_rollout.step(
                {active, :shadow, remaining, persisted, evidence, threshold, mode, version},
                signal
              ) do
           {:close_shadow, {next_active, :idle, 0, next_persisted, _, _, :equiv, next_version}} ->
             next_active === active and
               next_persisted === persisted and
               next_version === version

           _ ->
             false
         end),
      proof: ~LEAN"""
      grind
      """
  end
end
