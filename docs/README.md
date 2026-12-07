# Start & Architecture

**Ledger projection** compiles declarative specifications in `specs/` into verified C99 workers, Erlang/OTP controllers, PostgreSQL/SQLite SQL, and responsive CSS. Trusted Rosette verifiers check arithmetic, conservation, linear journal effects, bag-level SQL equivalence, and semantic tenant isolation. The K-IR worker code is lowered from a residual program that Z3 re-validates against the K-IR interpreter on every compile ([Ledger kernels](kernel.md)); OTP supervises the live control plane and durable storage while tiny C99 workers execute pure transitions with zero mutable state of their own.

## Start

With locked Nix inputs and build dependencies cached locally:

```sh
nix flake check --offline        # run all 11 formal, DST, Erlang, SQLite, Postgres, and docs checks
nix build --offline              # build result/bin/ledger-worker (stripped C99 binary)
nix build --offline .#queries    # emit verified PostgreSQL + SQLite SQL bundles
nix build --offline .#checkout   # emit verified checkout CSS
nix build --offline .#docs       # build static HTML guide into result/
```

Without Nix (requires Racket + Rosette, Z3, Maude, Erlang/OTP, a C99 compiler, SQLite, and PostgreSQL in `PATH`):

```sh
./check.sh
```

On Linux with `solo5` available in nixpkgs, you can also cross-build the freestanding unikernel targets:

```sh
nix build --offline .#ledger-solo5   # emits result/share/ledger.{hvt,spt}
```

For optional Tier 1.5 Lean 4 BEAM verification (requires Lean `>= 4.36.0` via `elan`):

```sh
nix develop .#lynx
sh checks/check-lynx.sh
```

## First steps

Compile the default 4-account ledger specification (`specs/ledger.json`) with its policy module (`specs/ledger-policy.rkt`):

```sh
racket compiler/compiler.rkt --json --module ledger_ref specs/ledger.json /tmp/out specs/ledger-policy.rkt
```

```json
{"ok":true}
```

Inspect the generated C99 transition kernel (`/tmp/out/kernel.c`), the Erlang reference oracle (`/tmp/out/ledger_ref.erl`), the validated residual (`/tmp/out/ledger_ref.rir`) and `/tmp/out/evidence/`. Then break a guard and re-run. For example, remove `["!=", "from", "to"]` from `transfer`. The compiler writes nothing, exits `1`, and prints the diagnostic on stderr (`compiler/diagnostics.rkt:21-29`). `checks/check-mutations.rkt:23-39` pins this case as rule `conservation`, transition `transfer`, with `from = to` in the model:

```json
{
  "ok": false,
  "stage": "core",
  "rule": "conservation",
  "transition": "transfer",
  "expr": "(\"set\" (\"set\" \"balances\" \"from\" (\"-\" (\"get\" \"balances\" \"from\") \"amount\")) \"to\" (\"+\" (\"get\" \"balances\" \"to\") \"amount\"))",
  "reason": "cannot derive safety for (\"set\" (\"set\" \"balances\" \"from\" (\"-\" (\"get\" \"balances\" \"from\") \"amount\")) \"to\" (\"+\" (\"get\" \"balances\" \"to\") \"amount\"))",
  "model": { "amount": 1, "balance0": 1, "balance1": 1, "balance2": 1, "balance3": 1, "from": 3, "frozen0": 0, "frozen1": 0, "frozen2": 0, "frozen3": 0, "to": 3 }
}
```

Z3 chooses the model values. The model keys are the signature's inputs followed by its `diag` cell keys (`compiler/kir-sig.rkt:210`).

Every compiler front end (`compiler.rkt`, `q-compiler.rkt`, `layout.rkt`, `rollout-compiler.rkt`) uses the same `--json` diagnostic envelope. Counterexamples are concrete inputs that violate the rule and can be fed directly to `compiler/cegis.rkt` or an external proposer.

## Two-plane architecture

The runtime splits into two strictly separated planes so durable state never lives inside native C code and hot-path arithmetic never depends on OTP scheduling:

```text
  specs/*.json, *.rkt
        │
        ▼
  compiler/ (Rosette + Z3 + Maude)
   ├── K-IR  ──▶ kernel.c, ledger_ref.erl
   ├── Q-IR  ──▶ queries.pg.sql, queries.sqlite.sql, queries.manifest.json
   ├── T-IR  ──▶ rollout.maude, ledger_rollout.erl, rollout.h
   └── CSS   ──▶ checkout.css
        │
        ▼
  ┌────────────────────────────────────────────┐
  │ Control plane (Erlang/OTP: runtime/)       │
  │  ledger_sup ─▶ ledger_ctl ─▶ ledger_store  │
  │               (active + shadow workers)    │
  └──────────────────────┬─────────────────────┘
                         │ pure frame I/O
                         ▼
  ┌────────────────────────────────────────────┐
  │ Data plane (C99: worker/)                  │
  │  worker_app.c + kernel.c                   │
  │  backends: POSIX | DST | Solo5 (HVT/SPT)   │
  └────────────────────────────────────────────┘
```

1. **Control plane (`runtime/`):** Plain Erlang/OTP (`ledger_sup`, `ledger_ctl`, `ledger_store`). Owns account state, command-ID idempotency receipts, shadow rollout coordination, crash recovery, and fenced durable commits (`disk_log` or PostgreSQL via `pg_port.c`).
2. **Data plane (`worker/`):** Pure C99 state machine (`worker_app.c` + generated `kernel.c`). Reads one `InputFrame`, evaluates one verified transition, writes one `OutputFrame`, and exits cleanly on EOF or stop frame. It holds no disk handles, no sockets, and no mutable state across frames.

## Flake checks and packages

All eleven checks run offline via `nix flake check --offline`:

| Check | Script or command | What it qualifies |
| --- | --- | --- |
| `kir` | `raco test` over the K-IR modules, plus `checks/check-emitter-purity.rkt`, `checks/check-kir-lint.rkt` and `checks/tcb-report.sh` | K-IR unit tests and differentials, emitter purity, the interpreter binding-time lint, and the TCB report with its module-classification gate |
| `g1-mutants` | `checks/check-interp-mutants.sh` | Every interpreter and emitter mutant in `checks/mutants/` is caught by its listed catchers. Also the no-op canary, the alpha-rename, shape-variant, determinism and 5-cell ABI-width controls |
| `compiler` | `raco test compiler/*.rkt` | Kernel proofs, LCF isolation, Q-IR, Datalog, rollout, layout, CEGIS |
| `rollout` | `checks/check-rollout.sh` | Maude 6-property finite model check + generated artifact parity |
| `layout` | `checks/check-layout.sh` | Z3 checkout layout optimization + integer viewport sweep (`320..2560px`) |
| `solo5-abi` | `checks/check-solo5.sh` | Freestanding Solo5 C99 worker against mocked `solo5_*` ABI |
| `dst` | `checks/check-dst.sh` | 2,000 × 64 seeded schedules with fault injection and replay |
| `ledger` | `checks/check-ledger.sh` | Native worker, 10,000-step oracle, 4 mutation tests, Erlang OTP & migration |
| `query` | `checks/check-query.sh` | Q-IR SQLite differential oracle (bag equality) + CEGIS repair loops |
| `postgres` | `checks/check-postgres.sh` | Offline ephemeral PostgreSQL + SQLite + `q-core` 3-way parity + epoch fencing |
| `docs` | `checks/check-docs.sh` | Builds deploy HTML from `docs/*.md` and checks all internal links & anchors |

Buildable Nix packages:

| Package | Command | Output |
| --- | --- | --- |
| `default` | `nix build --offline` | Stripped POSIX C99 worker (`result/bin/ledger-worker`) |
| `queries` | `nix build --offline .#queries` | Verified PostgreSQL + SQLite SQL and JSON manifest |
| `checkout` | `nix build --offline .#checkout` | Verified responsive checkout CSS |
| `docs` | `nix build --offline .#docs` | Deployable static HTML site (`index.html` … `boundaries.html`, `style.css`) |
| `ledger-solo5` | `nix build --offline .#ledger-solo5` | Linux-only freestanding `ledger.hvt` and `ledger.spt` images |

## Repository layout

| Directory | Contents |
| --- | --- |
| `specs/` | Declarative inputs: `ledger.json`, `ledger-v2.json`, `ledger-policy.rkt`, `q-schema.json`, `queries.json`, `rollout-spec.rkt`, `checkout.json` |
| `compiler/` | K-IR signature, interpreter, verifier, translation validation and lowerings (`kir-*.rkt`, `prims.rkt`, `residual.rkt`, `residual-eval.rkt`, `lower*.rkt`, `abi.rkt`; the trusted set is classified in `checks/tcb-report.sh`), the untrusted partial evaluator (`kir-pe.rkt`), the Q-IR kernel (`q-core.rkt`), sequent engine (`sequent.rkt`, `vc-scope.rkt`), compilers, and `cegis.rkt` |
| `runtime/` | Plain Erlang/OTP control plane (`ledger_sup.erl`, `ledger_ctl.erl`, `ledger_transport_port.erl`, `ledger_store*.erl`, `ledger_wire.erl`, `pg_port.c`) |
| `worker/` | C99 worker loop (`worker_app.c`) and platform backends (`platform_posix.c`, `platform_dst.c`, `platform_solo5.c`) |
| `generated/` | Checked-in reference outputs verified against the compilers (`rollout.maude`, `ledger_rollout.erl`, `schema.sql`) |
| `checks/` | Qualification scripts, differential oracles (`oracle.rkt`, `q-oracle.rkt`), fault injectors, `check-lynx.sh`, and SQLite/PostgreSQL C runners |
| `lynx/` | Self-contained Mix + Lean 4 (`josevalim/lynx`) BEAM proof project (`ledger_rollout`, `ledger_ref`/`v2`, concurrent `ledger_ctl`) |
| `docs/` | Markdown guide (`docs/*.md`) plus optional static HTML deploy builder (`docs/build.rkt`, `docs/style.css`) |

## Guide pages

* [Ledger Kernels (K-IR)](kernel.md) — Multi-account transitions, custom sequent rules, overflow & conservation proofs
* [Queries & Datalog (Q-IR)](queries.md) — Cosette K-relation equivalence, semantic tenant isolation, PII tainting, Postgres & SQLite
* [Rollout & Fenced Stores](rollout.md) — Shared Maude/Erlang/C rollout table, `equiv` vs `migrate`, `disk_log` & PostgreSQL fencing
* [Workers, DST & Solo5](workers.md) — 7-function `platform.h` ABI, seeded crash simulation, freestanding Solo5 unikernel
* [CEGIS, Layout & Harnesses](cegis.md) — `--json` diagnostic schema, `--proposer-cmd` repair loops, verified checkout CSS
* [Lean 4 BEAM Proofs (Lynx)](lynx.md) — Unbounded `K > 0` rollout proofs, compiled `ledger_ref`/`v2` translation validation, concurrent OTP interleavings
* [Proof Boundaries & TCB](boundaries.md) — Exact proof bounds (`M`, `D`, `NOT NULL`, `INT64`), caveats, and trusted computing base

To build the static HTML version for deployment (e.g. GitHub Pages), run `nix build --offline .#docs` or `racket docs/build.rkt docs/_site`—relative `.md` links are rewritten automatically to `.html`.
