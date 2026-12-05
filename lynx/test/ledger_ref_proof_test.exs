defmodule LedgerRefProofTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @int64_min -9_223_372_036_854_775_808
  @int64_max 9_223_372_036_854_775_807

  @doc false
  def i64?(x), do: is_integer(x) and x >= @int64_min and x <= @int64_max

  @doc false
  def valid_bal?(x), do: is_integer(x) and x >= 0 and x <= @int64_max

  @doc false
  def valid_flag?(x), do: x === 0 or x === 1

  @doc false
  def valid_balances?({b0, b1, b2, b3}) do
    valid_bal?(b0) and valid_bal?(b1) and valid_bal?(b2) and valid_bal?(b3)
  end

  def valid_balances?(_), do: false

  @doc false
  def valid_flags?({f0, f1, f2, f3}) do
    valid_flag?(f0) and valid_flag?(f1) and valid_flag?(f2) and valid_flag?(f3)
  end

  def valid_flags?(_), do: false

  @doc false
  def sum4({b0, b1, b2, b3}), do: b0 + b1 + b2 + b3

  @doc false
  def valid_tag?(t), do: t === -1 or t === 0 or t === 1 or t === 2 or t === 3

  laws "compiled ledger_ref and ledger_ref_v2 BEAM translation validation" do
    # Law 1 — Totality & Invariant Preservation on compiled :ledger_ref.step/6
    law ref_step_total_and_invariant(b0, b1, b2, b3, f0, f1, f2, f3, ev, from, to, amount),
      requires:
        valid_balances?({b0, b1, b2, b3}) and
          valid_flags?({f0, f1, f2, f3}) and
          i64?(ev) and i64?(from) and i64?(to) and i64?(amount),
      expects:
        (case :ledger_ref.step({b0, b1, b2, b3}, {f0, f1, f2, f3}, ev, from, to, amount) do
           {nb, nf, tag} -> valid_balances?(nb) and valid_flags?(nf) and valid_tag?(tag)
           _ -> false
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 2 — Exact Transfer Conservation on compiled :ledger_ref.step/6
    law ref_transfer_conservation(b0, b1, b2, b3, f0, f1, f2, f3, from, to, amount),
      requires:
        valid_balances?({b0, b1, b2, b3}) and
          valid_flags?({f0, f1, f2, f3}) and
          i64?(from) and i64?(to) and i64?(amount),
      expects:
        (case :ledger_ref.step({b0, b1, b2, b3}, {f0, f1, f2, f3}, 2, from, to, amount) do
           {nb, _, _} -> sum4(nb) === sum4({b0, b1, b2, b3})
           _ -> false
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 3 — Exact Deposit/Withdraw Delta & Rejection Preservation on compiled :ledger_ref.step/6
    law ref_deposit_withdraw_delta_and_reject(b0, b1, b2, b3, f0, f1, f2, f3, ev, from, to, amount),
      requires:
        valid_balances?({b0, b1, b2, b3}) and
          valid_flags?({f0, f1, f2, f3}) and
          i64?(ev) and i64?(from) and i64?(to) and i64?(amount),
      expects:
        (case :ledger_ref.step({b0, b1, b2, b3}, {f0, f1, f2, f3}, ev, from, to, amount) do
           {nb, nf, -1} ->
             nb === {b0, b1, b2, b3} and nf === {f0, f1, f2, f3}

           {nb, _, 0} ->
             ev === 0 and
               sum4(nb) === sum4({b0, b1, b2, b3}) + amount and
               sum4(nb) <= @int64_max

           {nb, _, 1} ->
             ev === 1 and
               sum4(nb) === sum4({b0, b1, b2, b3}) - amount and
               from >= 0 and from <= 3 and
               :erlang.element(from + 1, {f0, f1, f2, f3}) === 0

           {_, _, _} ->
             true
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 4a — Totality & Invariant Preservation on compiled :ledger_ref_v2.step/6
    law ref_v2_step_total_and_invariant(b0, b1, b2, b3, f0, f1, f2, f3, ev, from, to, amount),
      requires:
        valid_balances?({b0, b1, b2, b3}) and
          valid_flags?({f0, f1, f2, f3}) and
          i64?(ev) and i64?(from) and i64?(to) and i64?(amount),
      expects:
        (case :ledger_ref_v2.step({b0, b1, b2, b3}, {f0, f1, f2, f3}, ev, from, to, amount) do
           {nb, nf, tag} -> valid_balances?(nb) and valid_flags?(nf) and valid_tag?(tag)
           _ -> false
         end),
      proof: ~LEAN"""
      grind
      """

    # Law 4b — v2 Transfer Policy Refinement: Event = 2 and Amount > 100 ALWAYS rejects unchanged.
    law ref_v2_transfer_cap_refinement(b0, b1, b2, b3, f0, f1, f2, f3, from, to, amount),
      requires:
        valid_balances?({b0, b1, b2, b3}) and
          valid_flags?({f0, f1, f2, f3}) and
          i64?(from) and i64?(to) and i64?(amount) and
          amount > 100,
      expects:
        :ledger_ref_v2.step({b0, b1, b2, b3}, {f0, f1, f2, f3}, 2, from, to, amount) ===
          {{b0, b1, b2, b3}, {f0, f1, f2, f3}, -1},
      proof: ~LEAN"""
      grind
      """
  end

  laws "pure ledger_wire helpers" do
    # Pure migrate_v1_to_v2/2 preserves 4-account balance & flag tuples identically.
    law wire_migrate_v1_to_v2_preserves(b0, b1, b2, b3, f0, f1, f2, f3),
      requires:
        valid_balances?({b0, b1, b2, b3}) and valid_flags?({f0, f1, f2, f3}),
      expects:
        :ledger_wire.migrate_v1_to_v2({b0, b1, b2, b3}, {f0, f1, f2, f3}) ===
          {{b0, b1, b2, b3}, {f0, f1, f2, f3}},
      proof: ~LEAN"""
      grind
      """

    # Pure valid_event/2 returns true iff all 4 event components are signed 64-bit integers.
    law wire_valid_event_bounds(b0, b1, b2, b3, ev, from, to, amount),
      requires:
        valid_balances?({b0, b1, b2, b3}) and
          is_integer(ev) and is_integer(from) and is_integer(to) and is_integer(amount),
      expects:
        :ledger_wire.valid_event({b0, b1, b2, b3}, {ev, from, to, amount}) ===
          (i64?(ev) and i64?(from) and i64?(to) and i64?(amount)),
      proof: ~LEAN"""
      grind
      """
  end
end
