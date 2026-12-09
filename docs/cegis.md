# CEGIS, Layout & Harnesses

Every verifier in `compiler/` emits machine-readable JSON diagnostics with concrete counterexample models when invoked with `--json`. `compiler/cegis.rkt` wraps those verifiers in a Counterexample-Guided Inductive Synthesis (CEGIS) loop that feeds `(spec, diagnostic)` to either a deterministic offline proposer (`--proposer mock`) or any external command (`--proposer-cmd`), including an LLM agent—while holding the formal contracts fixed.

## Structured JSON diagnostic schema

On success, every compiler prints `{"ok":true}` to stdout and exits `0`. On failure, it prints a single JSON object to stderr and exits non-zero:

| Field | Type | Meaning |
| --- | --- | --- |
| `ok` | `false` | Verification failed |
| `stage` | string | Pipeline stage (see table below) |
| `rule` | string | Specific kernel check, sequent rule, or protocol rule that failed |
| `transition` | string or null | Transition or query name where the violation occurred |
| `expr` | string | S-expression or AST slice of the offending term |
| `reason` | string | Human-readable explanation |
| `model` | object | Concrete solver counterexample (inputs, tables, leaking columns, or state) |

All eight diagnostic stages across the repository:

| Stage | Emitted by | Example `model` payload |
| --- | --- | --- |
| `"core"` | `compiler/kir-verify.rkt` | `{"balance0": 9223372036854775807, "to": 0, "amount": 1}` |
| `"sequent"` | `compiler/kir-rules.rkt`, `specs/ledger-policy.rkt` | `{"balance0": 100, "frozen0": 1, "from": 0, "amount": 1}` |
| `"protocol"` | `compiler/protocol-rules.rkt` | `{"expected": "synced", "actual": "appended", "op": ["commit", "tx"]}` |
| `"layout"` | `compiler/layout.rkt` | `{"minViewport": 299, "required": 300}` |
| `"query-sequent"` | `compiler/q-rules.rkt` | `{"tenant_id": 1, "leaking_tables": ["accounts"]}` or `{"scope": "public", "pii_columns": ["contact"]}` |
| `"query-equiv"` | `compiler/q-core.rkt` | `{"params": {"tenant_id": 1}, "tables": {"accounts": [{"_mult": 2, ...}]}}` |
| `"datalog"` | `compiler/q-datalog.rkt` | Negative-cycle predicate dependency details |
| `"rollout"` | `compiler/rollout-compiler.rkt` | Malformed transition or field reference |

## Running `compiler/cegis.rkt`

Run the built-in offline proposer (`--proposer mock`) against any target:

```sh
# 1. Ledger spec repair (core overflow or missing journal-sync)
racket compiler/cegis.rkt --proposer mock --policy specs/ledger-policy.rkt --module ledger_ref \
  broken-ledger.json /tmp/cegis-ledger

# 2. Q-IR repair (tenant leak or broken Cosette opt rewrite)
racket compiler/cegis.rkt --query --proposer mock --schema specs/q-schema.json \
  broken-queries.json /tmp/cegis-queries

# 3. Layout spec repair (infeasible viewport width)
racket compiler/cegis.rkt --layout --proposer mock \
  broken-checkout.json /tmp/cegis-layout
```

When verification succeeds, `cegis.rkt` writes the repaired spec to `<output>/verified.json` and prints:

```text
verified after 2 iteration(s)
```

Full CLI flag reference:

| Flag | Purpose |
| --- | --- |
| `--policy PATH` | Policy rule module for ledger mode (e.g. `specs/ledger-policy.rkt`) |
| `--schema PATH` | Schema catalog JSON for `--query` mode (defaults to `specs/q-schema.json`) |
| `--layout` | Switch verifier target to `compiler/layout.rkt` |
| `--query` | Switch verifier target to `compiler/q-compiler.rkt` |
| `--max-iters N` | Maximum synthesis iterations before failing (default `4`) |
| `--proposer mock` | Use built-in deterministic offline proposer (zero network) |
| `--proposer-cmd EXE` | Pipe `{"spec": ..., "diagnostic": ...}` to an external executable on stdin and read replacement spec JSON from stdout |

## Connecting an external LLM or solver harness

Any executable that reads `{"spec": ..., "diagnostic": ...}` on `stdin` and writes one candidate JSON spec to `stdout` plugs straight into `--proposer-cmd`:

```sh
racket compiler/cegis.rkt --query --schema specs/q-schema.json \
  --proposer-cmd ./my-proposer.sh --max-iters 6 \
  broken-queries.json /tmp/cegis-out
```

Because `cegis.rkt` never lets the proposer edit `compiler/core.rkt`, `compiler/q-core.rkt`, `specs/ledger-policy.rkt`, or `specs/q-schema.json`, an untrusted LLM proposer can iterate freely on candidate specs or query optimizations without any way to weaken the proof obligations.

`raco test compiler/cegis.rkt` exercises five offline regression loops: missing `transfer` overflow guard, missing `journal-sync` before `commit`, infeasible `minViewport` in `checkout.json`, missing `tenant_id` filter caught by `Rule:Tenant-Isolation`, and both `distinct`-drop and predicate-drop bugs caught by `verify-q-equiv`.

## Verified responsive layout (`compiler/layout.rkt`)

The same Rosette + Z3 machinery compiles `specs/checkout.json` into responsive CSS (`checkout.css`) with guaranteed touch targets and non-overlapping geometry:

```json
{
  "minViewport": 320,
  "maxViewport": 2560,
  "padding": 16,
  "minGap": 12,
  "maxGap": 24,
  "minHeight": 44,
  "buttons": [128, 128]
}
```

Compile and verify:

```sh
racket compiler/layout.rkt specs/checkout.json /tmp/checkout.css
sh checks/check-layout.sh
```

`compiler/layout.rkt` uses Z3 optimization to pick the largest integer gap in `[minGap, maxGap]` that satisfies non-overlap and padding bounds across `[minViewport, maxViewport]` while enforcing `min-height >= 44px`. `checks/check-layout.rkt` then independently sweeps every integer viewport width from `320px` to `2560px` against the emitted CSS file to confirm geometry without trusting the optimizer's emitter.
