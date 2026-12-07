# Ledger projection

A compiler and live runtime that specializes declarative specs into verified C99 workers (lowered from a residual program that Z3 translation-validates against the K-IR interpreter on every compile), Erlang/OTP controllers, PostgreSQL/SQLite SQL, and responsive CSS—backed by Rosette, Maude, and deterministic simulation.

You write behavioral transitions (`K-IR`), relational and Datalog queries (`Q-IR`), rollout state machines (`T-IR`), and layout constraints in `specs/`. Trusted Rosette verifiers (`compiler/kir-verify.rkt` with `compiler/kir-tv.rkt` for K-IR, `compiler/q-core.rkt` for Q-IR) check signed 64-bit arithmetic, conservation, linear journal effects, bag-level SQL equivalence, and semantic tenant isolation independently of user-extensible sequent rules. Erlang/OTP supervises the live control plane and durable commits; tiny, replaceable C99 workers execute pure transitions with zero mutable state of their own.

Full guide: [`docs/README.md`](docs/README.md) (browse directly as Markdown, or build deployable HTML with `nix build --offline .#docs`).

## Start

With locked Nix inputs and build dependencies cached locally:

```sh
nix flake check --offline        # runs all 11 formal, DST, OTP, SQLite, Postgres, and docs checks
nix build --offline              # result/bin/ledger-worker (stripped C99 worker)
nix build --offline .#queries    # result/{schema,queries}_{pg,sqlite}.sql
nix build --offline .#checkout   # result/checkout.css
nix build --offline .#docs       # static HTML documentation site
```

Without Nix (with Racket, Rosette, Z3, Maude, Erlang, PostgreSQL, SQLite, and a C99 compiler on `PATH`):

```sh
./check.sh
```

## First steps

Compile the four-account ledger spec with structured JSON output:

```sh
racket compiler/compiler.rkt --json --module ledger_ref specs/ledger.json /tmp/out specs/ledger-policy.rkt
# {"ok":true}
```

Remove the destination overflow guard from `transfer` and the compiler rejects it with a concrete Z3 counterexample on stderr:

```json
{
  "ok": false,
  "stage": "core",
  "rule": "signed-range",
  "transition": "transfer",
  "expr": "(\"+\" (\"get\" \"balances\" \"to\") \"amount\")",
  "reason": "cannot derive safety for (\"+\" (\"get\" \"balances\" \"to\") \"amount\")",
  "model": {
    "from": 0, "to": 1, "amount": 1,
    "balance0": 1, "balance1": 9223372036854775807, "balance2": 0, "balance3": 0,
    "frozen0": 0, "frozen1": 0, "frozen2": 0, "frozen3": 0
  }
}
```

Compile verified relational and stratified Datalog RBAC queries for PostgreSQL and SQLite:

```sh
racket compiler/q-compiler.rkt --json specs/q-schema.json specs/queries.json /tmp/q
# {"ok":true}
```

Run the offline CEGIS repair loop (or plug in an external LLM proposer via `--proposer-cmd`):

```sh
racket compiler/cegis.rkt --query --proposer mock specs/queries.json /tmp/repaired
# verified after 1 iteration(s)
```

## What each check qualifies

| Check (`nix flake check`) | Script | What it proves or exercises |
| :--- | :--- | :--- |
| `kir` | `raco test` over the K-IR modules + purity, lint and `checks/tcb-report.sh` | K-IR interpreter, verifier, partial evaluator, translation validation and lowerings; emitter purity; TCB report and module-classification gate |
| `g1-mutants` | `checks/check-interp-mutants.sh` | Every interpreter/emitter mutant in `checks/mutants/` is killed by its catchers; no-op canary, alpha-rename, shape-variant, determinism and 5-cell ABI-width controls |
| `compiler` | `raco test compiler/*.rkt` | Sequent rules, VC isolation, K-IR verifier, `q-core.rkt`, Datalog stratification, Maude mutations, CEGIS repairs |
| `rollout` | `checks/check-rollout.sh` | Drift check (`cmp`) + Maude model check (`K=1,2,5`) for `equiv` & `migrate` rollouts |
| `dst` | `checks/check-dst.sh` | 2,000 × 64 seeded crash/sync/rollout schedules (v1 & v2) under ASan/UBSan (UBSan only on Darwin 27, `checks/check-native.sh:6-7`) + `--selftest-fault` + reply digest vs `checks/golden/dst.digest` |
| `ledger` | `checks/check-ledger.sh` | 10,000-event oracle replay, shadow faults, live `v1 -> v2` migration, `SIGKILL` recovery, torn-journal refusal, split-brain sim |
| `query` | `checks/check-query.sh` | Rosette K-relation equivalence & tenant non-interference + real SQLite exact bag differential check |
| `postgres` | `checks/check-postgres.sh` | Ephemeral offline PostgreSQL: `CHECK` constraints, `Postgres == SQLite == q-core`, real `FOR UPDATE` epoch fencing |
| `solo5-abi` | `checks/check-solo5.sh` | Freestanding C99 compilation against vendored `solo5.h` + mock tender execution |
| `layout` | `checks/check-layout.sh` | Rosette gap optimization + independent CSS box-model sweep across `320px..2560px` |
| `docs` | `checks/check-docs.sh` | Builds deploy HTML from `docs/*.md` + verifies every internal link and anchor |

## Packages

| Package | Output | Notes |
| :--- | :--- | :--- |
| `.#default` | `bin/ledger-worker` | Stripped C99 4-account POSIX worker |
| `.#queries` | `{schema,queries}_{pg,sqlite}.sql` | Verified DDL + parameterized queries + `WITH RECURSIVE` RBAC |
| `.#checkout` | `checkout.css` | Verified flexbox layout stylesheet |
| `.#docs` | `index.html`, `*.html`, `style.css` | Deployable static HTML site built from `docs/*.md` (zero external assets) |
| `.#ledger-solo5` *(Linux)* | `share/ledger.{hvt,spt}`, `bin/solo5-run` | Freestanding Solo5 unikernel images + Albatross manifest |

## Repository layout

| Directory | Role |
| :--- | :--- |
| `specs/` | Declarative inputs (`ledger.json`, `ledger-v2.json`, `ledger-policy.rkt`, `rollout-spec.rkt`, `q-schema.json`, `queries.json`, `checkout.json`) |
| `compiler/` | Compile-time formal brain: the K-IR signature, interpreter, verifier, translation validation and lowerings (`kir-sig`, `kir-interp`, `kir-dom`, `prims`, `kir-verify`, `kir-tv`, `residual`, `lower*`, `abi`; trusted set classified in `checks/tcb-report.sh`), the untrusted partial evaluator (`kir-pe.rkt`), the Q-IR kernel (`q-core.rkt`), sequent engine (`sequent.rkt`, `vc-scope.rkt`), Datalog, and `cegis.rkt` |
| `runtime/` | Living Erlang/OTP control plane (`ledger_sup`, `ledger_ctl`, `ledger_transport_port`, `ledger_wire`, `ledger_store*`, `pg_port.c`) |
| `worker/` | Replaceable C99 compute plane (`platform.h`, `worker_app.c`, POSIX, DST, and Solo5 backends) |
| `generated/` | Checked-in reference snapshots verified for drift (`rollout.maude`, `ledger_rollout.erl`, `schema.sql`) |
| `checks/` | Offline qualification scripts, differential oracles, and fault fixtures |
| `lynx/` | Self-contained Mix + Lean 4 (`josevalim/lynx`) BEAM proof project and pure process transport |
| `docs/` | Markdown guide (`docs/*.md`) + optional static HTML deploy builder (`docs/build.rkt`, `docs/style.css`) |

## Guide contents

* [Start & architecture](docs/README.md) — Two-plane runtime, build & verify, first steps
* [Ledger kernels (`K-IR`)](docs/kernel.md) — Multi-account transitions, custom sequent rules, overflow & conservation proofs
* [Queries & Datalog (`Q-IR`)](docs/queries.md) — Cosette K-relation equivalence, tenant non-interference, PII tainting, Postgres & SQLite
* [Rollout, migration & stores (`T-IR`)](docs/rollout.md) — Shared Maude/Erlang/C rollout table, `equiv` vs `migrate`, `disk_log` & PostgreSQL fencing
* [Workers, DST & Solo5](docs/workers.md) — `platform.h`, seeded crash simulation, `--replay-seed`, freestanding Solo5 ABI
* [CEGIS, layout & harnesses](docs/cegis.md) — `--json` diagnostic schema, `--proposer-cmd`, outer LLM repair loops, CSS layout verification
* [Lean 4 BEAM proofs (`lynx/`)](docs/lynx.md) — Unbounded `K > 0` rollout proofs, compiled `ledger_ref`/`v2` validation, concurrent OTP interleavings
* [Proof boundaries & TCB](docs/boundaries.md) — Exact proof bounds (`M`, `D`, `NOT NULL`, `INT64`), what is proved vs. tested vs. trusted

## Tier 1.5: Lean 4 BEAM verification (`lynx/`)

An optional, self-contained Mix project in [`lynx/`](lynx/README.md) uses [`josevalim/lynx`](https://github.com/josevalim/lynx) to prove properties directly on compiled BEAM bytecode inside Lean 4's kernel (zero `sorry`, zero `native_decide`, exported via `LYNX_EXPORT=1`) without touching the 11 offline Nix checks:

```sh
nix develop .#lynx        # Erlang, Elixir, Racket, Z3 (install Lean >= 4.36.0 via elan)
sh checks/check-lynx.sh   # stages BEAM targets, runs LYNX_EXPORT=1 mix test, checks 2 rollout mutations fail
```

* **Proved unconditionally in Lean 4:** unbounded `K > 0` rollout invariants on compiled `ledger_rollout.beam` (totality, no early promotion, exact evidence, monotonic `v2` & persisted worker, abort safety), translation validation of compiled `ledger_ref.beam` and `ledger_ref_v2.beam` (totality, invariants, transfer conservation, deposit/withdraw deltas, `v2` transfer cap `> 100`), pure `ledger_wire:migrate_v1_to_v2/2` and `valid_event/2`, and exhaustive OTP process interleavings of `ledger_ctl` + `ledger_store_sim` + `ledger_transport_proc` (split-brain epoch fencing, idempotent retry/conflict, shadow crash/mismatch isolation, and live promotion `reaches:`).
* **Outside Lynx (covered by existing offline checks):** OS ports (`ledger_transport_port`), C99 workers, `disk_log`, `libpq`/PostgreSQL, Solo5 unikernels, and string/binary codec BIFs (`binary_to_integer` / `io_lib:format` in `ledger_wire:encode/decode`).
