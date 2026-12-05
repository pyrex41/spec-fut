defmodule LedgerCtlConcurrentProofTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @z {0, 0, 0, 0}

  defp start_ctl(store_pid, worker_spec \\ :v1) do
    args = {worker_spec, {:ledger_store_sim, {store_pid, :ledger, 4}}, :ledger_transport_proc}
    :gen_server.start_link(:ledger_ctl, args, [])
  end

  @doc false
  def run_split_brain_fencing do
    {:ok, store} = :ledger_store_sim.start_link()
    {:ok, ctl_a} = start_ctl(store, :v1)

    # Controller A (epoch 1) commits initial deposit of 10
    {{10, 0, 0, 0}, @z, 0} = :gen_server.call(ctl_a, {:event, <<"a1">>, 0, 0, 0, 10})

    # Controller B opens epoch 2 on the same ledger
    {:ok, ctl_b} = start_ctl(store, :v1)

    mon_a = Process.monitor(ctl_a)

    # Issue a stale write on Controller A concurrently with a valid write on Controller B
    parent = self()

    spawn(fn ->
      res_a = :gen_server.call(ctl_a, {:event, <<"stale_a">>, 0, 0, 0, 99})
      send(parent, {:res_a, res_a})
    end)

    res_b = :gen_server.call(ctl_b, {:event, <<"b1">>, 0, 0, 0, 5})

    res_a =
      receive do
        {:res_a, r} -> r
      end

    a_stopped =
      receive do
        {:DOWN, ^mon_a, :process, ^ctl_a, :normal} -> true
      end

    :gen_server.stop(ctl_b)
    # Reopen epoch 3 to read committed durable balances from ledger_store_sim
    {{_, _, _}, final_b, final_f, _, _} = :ledger_store_sim.open({store, :ledger, 4})
    :gen_server.stop(store)

    res_a === {:error, :stale_epoch} and
      a_stopped and
      res_b === {{15, 0, 0, 0}, @z, 0} and
      final_b === {15, 0, 0, 0} and
      final_f === @z
  end

  @doc false
  def run_idempotent_retry_and_conflict do
    {:ok, store} = :ledger_store_sim.start_link()
    {:ok, ctl} = start_ctl(store, :v1)

    r1 = :gen_server.call(ctl, {:event, <<"cmd1">>, 0, 0, 0, 10})
    r2 = :gen_server.call(ctl, {:event, <<"cmd1">>, 0, 0, 0, 10})
    conflict = :gen_server.call(ctl, {:event, <<"cmd1">>, 0, 0, 0, 11})

    :gen_server.stop(ctl)
    {{_, _, _}, final_b, final_f, _, _} = :ledger_store_sim.open({store, :ledger, 4})
    :gen_server.stop(store)

    r1 === {{10, 0, 0, 0}, @z, 0} and
      r2 === r1 and
      conflict === :command_id_conflict and
      final_b === {10, 0, 0, 0} and
      final_f === @z
  end

  @doc false
  def run_shadow_fault_isolation(bad_worker) do
    {:ok, store} = :ledger_store_sim.start_link()
    {:ok, ctl} = start_ctl(store, :v1)

    :shadowing = :gen_server.call(ctl, {:upgrade, bad_worker, 2})

    # Live deposit runs concurrently with shadow crash or mismatch
    res = :gen_server.call(ctl, {:event, <<"dep1">>, 0, 0, 0, 10})

    # Inspect controller runtime state: shadow must have cleanly reset to none
    {_, shadow, policy, b, f} = elem(:sys.get_state(ctl), 0)
    :gen_server.stop(ctl)
    {{_, _, _}, final_b, final_f, _, _} = :ledger_store_sim.open({store, :ledger, 4})
    :gen_server.stop(store)

    res === {{10, 0, 0, 0}, @z, 0} and
      shadow === :none and
      elem(policy, 0) === :old and
      elem(policy, 1) === :idle and
      b === {10, 0, 0, 0} and
      f === @z and
      final_b === {10, 0, 0, 0} and
      final_f === @z
  end

  @doc false
  def run_live_promotion do
    {:ok, store} = :ledger_store_sim.start_link()
    {:ok, ctl} = start_ctl(store, :v1)

    :shadowing = :gen_server.call(ctl, {:upgrade, :v1, 2})
    {{10, 0, 0, 0}, @z, 0} = :gen_server.call(ctl, {:event, <<"p1">>, 0, 0, 0, 10})
    {{25, 0, 0, 0}, @z, 0} = :gen_server.call(ctl, {:event, <<"p2">>, 0, 0, 0, 15})

    {_, shadow, policy, b, f} = elem(:sys.get_state(ctl), 0)
    :gen_server.stop(ctl)
    :gen_server.stop(store)

    shadow === :none and
      elem(policy, 0) === :candidate and
      elem(policy, 1) === :idle and
      elem(policy, 3) === :candidate and
      elem(policy, 4) === 2 and
      b === {25, 0, 0, 0} and
      f === @z
  end

  laws "ledger_ctl concurrent OTP verification across interleavings" do
    # Scenario A — Split-Brain Epoch Fencing:
    # Once Controller B opens epoch 2, Controller A can never commit a new write,
    # stops cleanly, and committed state holds only valid epoch-ordered writes.
    law split_brain_epoch_fencing,
      expects: run_split_brain_fencing(),
      proof: ~LEAN"""
      grind
      """

    # Scenario B — Idempotent Retry & Conflict Safety:
    # Replaying CmdId increases balance at most once; mismatched payload returns command_id_conflict.
    law idempotent_retry_and_conflict,
      expects: run_idempotent_retry_and_conflict(),
      proof: ~LEAN"""
      grind
      """

    # Scenario C1 — Shadow Worker Crash Isolation (crash before or during event):
    law shadow_crash_isolation,
      expects: run_shadow_fault_isolation(:crash_immediately) and run_shadow_fault_isolation(:crash_on_call),
      proof: ~LEAN"""
      grind
      """

    # Scenario C2 — Shadow Worker Mismatch Isolation:
    law shadow_mismatch_isolation,
      expects: run_shadow_fault_isolation(:mismatch),
      proof: ~LEAN"""
      grind
      """

    # Scenario D — Valid Live 2-Match Promotion Reachability:
    law valid_live_promotion_reachable,
      reaches: run_live_promotion(),
      proof: ~LEAN"""
      grind
      """
  end
end
