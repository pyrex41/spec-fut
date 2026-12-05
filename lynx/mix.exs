defmodule LedgerLynx.MixProject do
  use Mix.Project

  def project do
    [
      app: :ledger_lynx,
      version: "0.1.0",
      elixir: "~> 1.18",
      start_permanent: Mix.env() == :prod,
      elixirc_paths: ["lib"],
      # Stage compiled Erlang sources (generated/ledger_rollout.erl, runtime/ledger_*.erl,
      # and freshly compiled ledger_ref.erl / ledger_ref_v2.erl) into lynx/generated/ via
      # checks/check-lynx.sh so BEAM bytecode includes debug_info for Lynx Core Erlang lifting.
      erlc_paths: ["lib", "generated"],
      erlc_options: [:debug_info, :warnings_as_errors],
      deps: deps()
    ]
  end

  def application do
    [
      extra_applications: [:logger]
    ]
  end

  defp deps do
    [
      {:lynx, github: "josevalim/lynx", only: :test}
    ]
  end
end
