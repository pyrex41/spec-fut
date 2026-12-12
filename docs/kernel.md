# Ledger Kernels (`K-IR`)

`compiler/core.rkt` is a small trusted Rosette kernel that checks N-account ledger transitions (`1 <= accounts <= 64`) for signed 64-bit arithmetic safety, array bounds, balance conservation, and non-negativity, then emits standalone C99 (`kernel.c`) and Erlang (`ledger_ref.erl`) from the same checked AST. User-supplied business rules run in an untrusted sequent layer (`compiler/sequent.rkt`) that can only narrow acceptance—never bypass kernel proofs.

## A ledger spec in practice

Each transition in `specs/ledger.json` is a 6-element JSON tuple: `[name, guard, next-balances, next-frozen, conservation-mode, protocol-effects]`.

```json
{
  "accounts": 4,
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
racket compiler/compiler.rkt specs/ledger.json /tmp/ledger-out specs/ledger-policy.rkt
```

The compiler writes three files into `/tmp/ledger-out/`:

| File | Role |
| --- | --- |
| `account_capacity.h` | Defines `NUM_ACCOUNTS` (`4` for `specs/ledger.json`, `1..64` supported) |
| `kernel.c` | Pure C99 `step(...)` function with zero libc or heap dependencies |
| `ledger_ref.erl` | Pure Erlang reference oracle used by differential tests and mutation checks |

## What the trusted kernel proves

For every transition, `compiler/core.rkt` introduces fresh symbolic signed 64-bit pre-states (`balances[0..N-1]`, `frozen[0..N-1]`) and symbolic inputs (`from`, `to`, `amount`) inside `fresh-vc` (`compiler/vc-scope.rkt`), assuming the pre-state invariant (`0 <= balances[i] <= INT64_MAX`, `0 <= frozen[i] <= 1`). It then asks Z3 to prove:

1. **No signed 64-bit overflow or underflow:** Every `+` and `-` subexpression stays within `[-2^63, 2^63 - 1]` whenever the transition guard holds.
2. **Array bounds safety:** Every `get` and `set` index satisfies `0 <= idx < N`.
3. **Post-state preservation:** Every post-state balance remains non-negative and within signed 64-bit bounds, and every `frozen[i]` stays in `{0, 1}`.
4. **Conservation mode:** Total balance `sum(balances')` matches the declared mode relative to `sum(balances)`:

| Mode | Proven obligation when guard holds |
| --- | --- |
| `"credit"` | `sum(balances') = sum(balances) + amount` and `sum(balances') <= INT64_MAX` |
| `"debit"` | `sum(balances') = sum(balances) - amount` |
| `"preserve"` | `sum(balances') = sum(balances)` (used by `transfer` and `freeze`) |

If any guard fails at runtime, the generated `step` function returns the pre-state unchanged with tag `-1`. Otherwise it returns the new state with the 0-based transition index (`0=deposit`, `1=withdraw`, `2=transfer`, `3=freeze`).

## Extensible sequent rules (`specs/ledger-policy.rkt`)

Domain policies live outside the trusted kernel as `define-rule` clauses in `compiler/ledger-rules.rkt` and user modules like `specs/ledger-policy.rkt`. For example, `specs/ledger-policy.rkt` enforces that withdrawals from frozen accounts are impossible and that `transfer` always requires `amount > 0`:

```racket
(define-rule (withdraw-unfrozen G recur) (list 'policy 'withdraw guard nb nf) ()
  => (begin
       (unless (unsat? (fresh-vc
                        (define-values (b f from to a) (symbolic-env))
                        (verify (assert (implies (eval-bool guard b f from to a)
                                                 (= (list-ref f from) 0))))))
         (raise-diagnostic "frozen account may withdraw"))
       (term 'policy-ok #t)))
```

Policies are checked with a bounded sequent derivation fuel of `128` steps (`compiler/sequent.rkt`).

## LCF isolation (`compiler/vc-scope.rkt`)

Because policy modules are user-extensible, the compiler enforces an LCF-style trusted boundary:

* **Concrete ASTs only:** `core.rkt` rejects any non-concrete (symbolic) AST node before verification or code emission.
* **Isolated solver contexts:** Every verification condition runs inside `(fresh-vc ...)`, which installs a clean `vc`, checks that no ambient path condition leaked in, and restores state on exit.
* **Explicit rejection tests:** `compiler/compiler.rkt` ships unit tests verifying that three hostile policy patterns—`unchecked` (trying to emit code without kernel checking), `ambient` (leaking a Rosette `assume` from a rule into the kernel), and `nested-symbolic` (smuggling a symbolic AST term)—are all rejected.

> A buggy policy module can falsely reject a valid spec, or fail to catch a domain bug, but it can never trick `core.rkt` into emitting C99 code with unchecked overflow, out-of-bounds indexing, or broken conservation.

## Linear journal protocol (`compiler/protocol-rules.rkt`)

The sixth element of each transition specifies its host durability protocol as a sequence of operations on a linear transaction token (`tx`). `compiler/protocol-rules.rkt` verifies every trace using a linear state machine before code generation:

| Operation | Required token state | Next token state |
| --- | --- | --- |
| `["begin", "tx"]` | absent | `open` |
| `["journal-append", "tx"]` | `open` | `appended` |
| `["journal-sync", "tx"]` | `appended` | `synced` |
| `["commit", "tx"]` | `synced` | consumed (must be empty at end) |

Omitting `journal-sync` before `commit`, duplicating `commit`, or leaving an uncommitted token produces a `"stage": "protocol"` JSON diagnostic that `compiler/cegis.rkt` can repair automatically.

## Unified N-account wire format

The POSIX worker (`worker/platform_posix.c`) and Erlang controller (`runtime/ledger_wire.erl`) exchange newline-delimited decimal lines carrying the full N-account frame:

| Direction | Fields (`N = NUM_ACCOUNTS`) |
| --- | --- |
| Request (controller → worker) | `b0 .. b(N-1) f0 .. f(N-1) event from to amount` (`2*N + 4` signed 64-bit ints) |
| Response (worker → controller) | `b0 .. b(N-1) f0 .. f(N-1) tag` (`2*N + 1` signed 64-bit ints; `tag = -1` on reject) |

Because `N` is parameterized cleanly from `1` to `64`, single-account and multi-account ledgers share one ABI, one wire codec, one worker loop, and one set of verification proofs. For optional Lean 4 translation validation directly on the compiled BEAM bytecode of `ledger_ref.erl` and `ledger_ref_v2.erl`, see [Lean 4 BEAM Proofs (Lynx)](lynx.md).

## Driving sequential array updates

The v2 transfer in `specs/ledger-v2.json` composes two pure adjustments within one guarded transaction.

```json
["adjust", ["adjust", "balances", "from", "-", "amount"], "to", "+", "amount"]
```

An adjustment expands to a write whose arithmetic reads the same array and index. The credit therefore initially reads the debited array. Under the transfer guard, Rosette proves the indices distinct, so the credit can read the original array instead. If the indices provably coincide, the read returns the written value. Otherwise the read stays intact. Expansion rejects intermediate bases above 512 flattened leaves.

`compiler/specialize.rkt` drives reads through finite write chains. The original expression must first pass the usual checks. For changed expressions the core rechecks bounds and arithmetic and proves every output cell equal under the original enabled path. The pass leaves guards, rejection behavior, tags and the transaction protocol alone. V1 retains its independent original-state formula for the missing-distinctness mutation test. Sequential adjustments alone would conserve supply even for a self-transfer.

C emission evaluates all indices and values before updating the by-value balances argument in order. Erlang uses the same residual expression. The oracle calls `checked-ledger` without specialization. Run `raco test compiler/specialize.rkt compiler/compiler.rkt` for the alias and mutation tests and `sh checks/check-ledger.sh` for differential replay.

The proof covers core expressions. Code generation is tested empirically. This first driving pass has no recursive folding or generalization and makes no runtime speed claim.
