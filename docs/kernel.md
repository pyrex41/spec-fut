# Ledger Kernels (`K-IR`)

A K-IR spec declares its state, inputs and proof domain in a required `signature` block (`compiler/kir-sig.rkt`). `compiler/kir-verify.rkt` proves every transition row with Rosette and Z3: signed 64-bit arithmetic safety, array bounds, per-field cell bounds and conservation (`1 <= accounts <= 64`, `compiler/kir-sig.rkt:124-125`). An untrusted online partial evaluator (`compiler/kir-pe.rkt`) then specializes the single K-IR interpreter (`compiler/kir-interp.rkt`) to the spec. Every compile re-proves its residual program equivalent to the interpreter with Z3 (`compiler/kir-tv.rkt`). The standalone C99 (`kernel.c`) and Erlang (`ledger_ref.erl`) are lowerings of that one validated residual (`compiler/lower-c.rkt`, `compiler/lower-erl.rkt`, `compiler/abi.rkt`; the pipeline is `kir-compile` in `compiler/kir-compile.rkt`, and `compiler/compiler.rkt` is the untrusted CLI driver that writes its output). User-supplied business rules run in an untrusted sequent layer (`compiler/sequent.rkt`). They can only narrow acceptance and can never bypass the proofs.

## A ledger spec in practice

`specs/ledger.json` has three top-level keys: `accounts`, `signature` and `transitions`.

- The signature names the state fields with their length and cell bounds (`balances` in `[0, INT64_MAX]` and `frozen` in `[0, 1]`, each of length 4), the selector (`event`), the inputs (`from`, `to`, `amount`) and the reject tag (`-1`).
- It also names the conserved field and its delta input (`balances`, `amount`) and the contract table (`preserve: 0`, `credit: 1`, `debit: -1`).

Each transition is a positional JSON tuple `[name, guard, <one update column per state field, in signature order>, contract, protocol-effects]` (`compiler/kir-sig.rkt:21-23`). For `specs/ledger.json` the tuple is `[name, guard, next-balances, next-frozen, contract, effects]`:

```json
{
  "accounts": 4,
  "signature": {
    "state": [
      {"name": "balances", "len": 4, "min": 0, "max": 9223372036854775807,
       "diag": "balance", "conserved": {"delta": "amount"}},
      {"name": "frozen", "len": 4, "min": 0, "max": 1, "diag": "frozen"}
    ],
    "selector": {"name": "event"},
    "input": [{"name": "from"}, {"name": "to"}, {"name": "amount"}],
    "output": {"tag": {"reject": -1}},
    "contracts": {"preserve": 0, "credit": 1, "debit": -1}
  },
  "transitions": [
    [
      "withdraw",
      ["and",
        ["<=", 0, "from"],
        ["<=", "from", 3],
        ["=", ["get", "frozen", "from"], 0],
        [">", "amount", 0],
        ["<=", "amount", ["get", "balances", "from"]]],
      ["set", "balances", "from", ["-", ["get", "balances", "from"], "amount"]],
      "frozen",
      "debit",
      [["begin", "tx"], ["journal-append", "tx"], ["journal-sync", "tx"], ["commit", "tx"]]
    ]
  ]
}
```

Compile it with the policy module:

```sh
racket compiler/compiler.rkt --module ledger_ref specs/ledger.json /tmp/ledger-out specs/ledger-policy.rkt
```

The compiler computes everything before it writes anything, so a rejected spec writes nothing. On success it writes these files into `/tmp/ledger-out/` (`compile-ledger` in `compiler/compiler.rkt`). The module name is the required `--module` argument; there is no default, and a spec that has its own `module` key must agree with it (`kir-compile` in `compiler/kir-compile.rkt`, `compile-args` in `compiler/compiler.rkt`):

| File | Role |
| --- | --- |
| `kir_abi.h` | The flat-word ABI header derived from the signature (`compiler/abi.rkt:8-16`). It defines `ABI_IN_WORDS`, `ABI_OUT_WORDS`, `ABI_STATE_WORDS`, the per-field `ABI_<field>_OFF/_LEN/_MIN/_MAX`, the selector and input offsets, `ABI_TAG_OFF`, `ABI_TAG_REJECT`, and the `InputFrame`/`OutputFrame` word arrays |
| `kernel.c` | C99 lowering of the validated residuals. `kir_step` and `kir_valid` (`compiler/lower-c.rkt:7-11`) and the ABI adapter `abi_valid`/`abi_step` (`compiler/abi.rkt:24-27`) are all `static`, and the file includes only `<stdint.h>` (`lower-kernel-c` in `compiler/kir-compile.rkt`) |
| `ledger_ref.erl` | Erlang lowering of the step residual, with event-literal clause heads and an `abi/0` frame layout (`compiler/lower-erl.rkt:8-19`, `compiler/lower-erl.rkt:253`). Differential tests and mutation checks use it as the reference |
| `ledger_ref.rir` | Stable print of the validated step and valid residual programs (`compiler/compiler.rkt:69-70`) |
| `evidence/obligations.json` | The obligations kir-verify discharged and the ones the partial evaluator erased (`compiler/obligations-report.rkt`, untrusted evidence formatting) |
| `evidence/tv-time.json` | Specialization and translation-validation wall-clock times. These are not deterministic, so the double-compile compare skips this file (`compiler/compiler.rkt:72-76`, `checks/check-ledger.sh:78-80`) |

## What the verifier proves

For each transition row, in row order, `compiler/kir-verify.rkt` does the following (`compiler/kir-verify.rkt:6-23`):

- It introduces one fresh symbolic integer per state cell, named by the field's `diag` key (`balance0..3`, `frozen0..3`), and one per input (`from`, `to`, `amount`) (`compiler/kir-verify.rkt:61-67`).
- It assumes the signature domain: every cell lies within its field's `min`/`max`, and every input within its port bounds, which default to int64 (`compiler/kir-verify.rkt:70-76`).
- It elaborates the guard and each update column through the sequent rules and evaluates them with the K-IR interpreter under the checking symbolic domain. Every obligation goes to Z3 in its own `fresh-vc` (`compiler/vc-scope.rkt`).

Z3 must prove:

1. **`signed-range`.** No `+` or `-` subexpression leaves `[-2^63, 2^63 - 1]` while the guard holds.
2. **`array-index`.** Every `get` and `set` index satisfies `0 <= idx < len` (`compiler/kir-interp.rkt:53-58`).
3. **`array-value`.** Every post-state cell stays within its field's signature bounds (`compiler/kir-verify.rkt:99-100`).
4. **Contracts** over the conserved field, built by the obligation plugin `contract-obligations` (`compiler/kir-contracts.rkt:79-97`) and discharged by kir-verify (`compiler/kir-verify.rkt:117`); the contract table's rules are `check-contracts!` (`compiler/kir-contracts.rkt:43-73`). Take `k` as the row's coefficient from the signature's contract table and `d` as the field's delta input:

| Obligation | Proven when the guard holds |
| --- | --- |
| `conservation` | `sum(balances') = sum(balances) + k * amount`, where `credit` gives `k = 1`, `debit` gives `-1`, and `preserve` (`transfer`, `freeze`) gives `0` |
| `total-supply` (only `k > 0`) | `sum(balances')` lies in `[max(INT64_MIN, len*min), INT64_MAX]` |
| `inductive-supply` | the same range for `sum(balances')`, assuming the old sum lies in it |

After every row is verified, a row whose guard is unsatisfiable in the domain is dropped as unreachable (`compiler/kir-verify.rkt:102-103, 120-121`).

The meaning of a step is `k-step` (`compiler/kir-interp.rkt:124-133`). It runs the first row whose index equals the selector. If that row's guard holds, the result is the new state with the 0-based row index as tag (`0=deposit`, `1=withdraw`, `2=transfer`, `3=freeze`). Otherwise, or when no row matches, the result is the unchanged state with the signature's reject tag `-1` (`compiler/kir-interp.rkt:105-122`).

## From verified rows to C and Erlang

- **Specialize (untrusted).** `specialize` (`compiler/kir-pe.rkt:244`) runs the interpreter under a partial-evaluation domain over the reachable rows. The result is a residual `step` program and a residual `valid` program in the closed residual IR (`compiler/residual.rkt:2-6`).
- **Translation validation (trusted).** `translation-validate` (`compiler/kir-tv.rkt`) checks three things on every compile. A failure is a `"stage": "specialize"` diagnostic (`compiler/kir-tv.rkt:22-25`):
  - TV1: the step residual equals `k-step` over all rows, unpruned, on every frame in the domain. The valid residual equals the signature bounds check on every int64 frame (`compiler/kir-tv.rkt:7-11`).
  - TV2: every `+`/`-` node of the final residual stays in int64 under its path condition. That is what lets the C lowering use plain `int64_t` arithmetic without undefined behaviour (`compiler/kir-tv.rkt:12-15`).
  - The obligations the partial evaluator erased are a subset of the ones kir-verify discharged (`compiler/kir-tv.rkt:16-18`).
- **Lowering.** The lowerings print the validated residuals. They are app-neutral and import only the residual grammar and the signature (`compiler/lower.rkt:2-3`, `compiler/lower-c.rkt:2-4`). `checks/check-emitter-purity.rkt` keeps application names out of their sources.

## Extensible sequent rules (`specs/ledger-policy.rkt`)

The core sequent rules live in `compiler/kir-rules.rkt` (`compiler/kir-rules.rkt:42-44`). A user module such as `specs/ledger-policy.rkt` can add `define-rule` clauses. They are tried before the core rules (`compiler/compiler.rkt:50`, `compiler/sequent.rkt:42-48`). `specs/ledger-policy.rkt` defines one business predicate, `positive-amount`, which elaborates to `(> x 0)` and is then checked by the core rules (`specs/ledger-policy.rkt:5-9`):

```racket
;; Business-level predicates elaborate to expressions checked by the core rules.
(define-rule (positive-amount G recur) (list "positive-amount" x)
  ([result <- G (list ">" x 0) 'bool]) => result)

(define rules (list positive-amount))
```

A rule may also carry its own `verify` obligations, which are discharged under the rule's context (`compiler/sequent.rkt:26-40`). Elaboration runs with a sequent derivation fuel of `128` steps (`compiler/kir-verify.rkt:89-90`).

## LCF isolation (`compiler/vc-scope.rkt`)

Because policy modules are user-extensible, the compiler enforces an LCF-style trusted boundary:

* **Concrete ASTs only.** kir-verify applies `concrete-tree?` (`compiler/kir-verify.rkt`) to every elaborated AST before evaluating or specializing it, and rejects symbolic terms (`compiler/kir-verify.rkt:91`).
* **Isolated solver contexts.** Every verification condition runs inside `(fresh-vc ...)`. It installs a clean `vc`, checks that no ambient path condition leaked in, and restores state on exit.
* **Explicit rejection tests.** `compiler/compiler.rkt` ships unit tests for four hostile rule patterns, and all four are rejected (`compiler/compiler.rkt:154-188`):
  - `unchecked` tries to emit an unchecked expression.
  - `wrong-sort` returns the wrong sort.
  - `ambient` leaks a Rosette `assume` from a rule.
  - `nested-symbolic` smuggles in a symbolic AST term.

> A buggy policy module can falsely reject a valid spec, or fail to catch a domain bug. It can never get kir-verify to accept, or the compiler to emit, code with unchecked overflow, out-of-bounds indexing, out-of-bounds cells or broken conservation.

## Linear journal protocol (`compiler/protocol-rules.rkt`)

The last element of each transition specifies its host durability protocol as a sequence of operations on a linear transaction token (`tx`). kir-verify checks every trace with `check-protocol` (`compiler/kir-verify.rkt:109`), a linear state machine, before code generation:

| Operation | Required token state | Next token state |
| --- | --- | --- |
| `["begin", "tx"]` | absent | `open` |
| `["journal-append", "tx"]` | `open` | `appended` |
| `["journal-sync", "tx"]` | `appended` | `synced` |
| `["commit", "tx"]` | `synced` | consumed (must be empty at end) |

Omitting `journal-sync` before `commit`, duplicating `commit`, or leaving an uncommitted token produces a `"stage": "protocol"` JSON diagnostic that `compiler/cegis.rkt` can repair automatically.

## Flat-word wire format

The frame layout comes from the signature (`compiler/kir-sig.rkt:226-229`):

- An input frame is the state fields' cells, flattened in signature order, then the selector, then the inputs.
- An output frame is the state cells at the same offsets, then the tag.

The POSIX worker (`worker/platform_posix.c:34-47`) and Erlang controller (`runtime/ledger_wire.erl`) exchange newline-delimited decimal lines of these words. For `specs/ledger.json`, with `N = 4` accounts:

| Direction | Words (`ABI_IN_WORDS` / `ABI_OUT_WORDS`) |
| --- | --- |
| Request (controller → worker) | `b0 .. b(N-1) f0 .. f(N-1) event from to amount` (`2*N + 4` signed 64-bit ints) |
| Response (worker → controller) | `b0 .. b(N-1) f0 .. f(N-1) tag` (`2*N + 1` signed 64-bit ints; `tag = -1` on reject) |

The platforms move `ABI_IN_WORDS` and `ABI_OUT_WORDS` words and know nothing else about the spec (`worker/platform.h:5-8`). A spec with a different number of accounts or state fields therefore needs no platform edits; `checks/check-abi-width.sh` exercises a 5-cell spec. For optional Lean 4 translation validation directly on the compiled BEAM bytecode of `ledger_ref.erl` and `ledger_ref_v2.erl`, see [Lean 4 BEAM Proofs (Lynx)](lynx.md). Those proofs predate the G1 Erlang shape change and stay UNKNOWN until they are re-run.
