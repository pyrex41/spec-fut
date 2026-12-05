# Ledger projection

The compiler elaborates a guarded ledger specification to one checked expression tree per guard and successor field. A concrete interpreter evaluates the unpruned table. Code generation emits C99 and LFE from the same trees and prunes only guards proved unreachable. OTP owns worker processes, journal writes and receipts. The native worker executes a pure transition over a state and event supplied by the host.

## Build and qualify

With the locked Nix inputs and build dependencies available locally:

```sh
nix flake check --offline
nix build --offline
nix build --offline .#checkout
```

The default package contains the stripped worker. The checkout package contains CSS. Provision the pinned toolchain and source dependencies before disconnecting a new machine. The four checks run locally without credentials, network services or a model API. The compiler check runs the Racket and Maude mutation suites; the rollout check verifies model generation and search results; the DST check runs the simulated worker; the ledger check exercises the real OTP controller and journal. Each has a separate Nix input set.

With Racket, Rosette, Z3, Maude, LFE, Erlang and a C99 compiler on PATH, run `./check.sh` for all four checks. On Darwin 27 the native checks run UBSan because the pinned ASan runtime hangs during initialization. Other supported targets use ASan and UBSan.

## Ledger and proof boundary

Rows of ledger.json contain an event name, guard, next balance, next frozen flag, output name and effect sequence. Accepted event and output tags are the row index; rejection preserves state and returns tag -1. Callers supply signed 64-bit amounts, a nonnegative signed 64-bit balance and a zero-or-one frozen flag. New ledgers start at zero, unfrozen.

Rules in ledger-policy.rkt are trusted Rosette extensions. For example, positive-amount derives its boolean result by applying the core greater-than operator. A rule returns a sort and a concrete tree. The compiler independently checks the returned tree under the actual path condition, with fresh verification conditions, before rendering either target. Verification covers intermediate signed arithmetic and successor ranges. Recursive judgment calls have depth 128. Solver queries have a ten-second timeout. Trusted host-language extensions can execute arbitrary code.

The transition checker also runs the declared effects through a linear protocol judgment. A named transaction proceeds from begin through journal-append and journal-sync to commit; abort consumes a live token at any stage. All tokens must be closed at exit. Five-field rows use the original journal append/sync/commit sequence. This judgment checks the declaration. Real journal ordering is exercised separately by the OTP qualification.

layout.rkt maximizes a feasible gap and verifies the fit inequality for every viewport width in the declared interval, assuming a viewport-width container. The CSS qualification covers this mathematical model; rendered fonts and browser layout require separate measurements.

## Rollout and recovery

rollout-spec.rkt declares guards, simultaneous state updates and effect commands for rollout. rollout-compiler.rkt emits the pure ledger_rollout.lfe module, rollout.maude and the DST rollout.h. To generate a model with threshold five, run `racket rollout-compiler.rkt /tmp/ledger-rollout 5`. The LFE machine accepts positive integer thresholds at runtime. The model fixes a threshold for finite exploration and includes an observation bit for a path containing an abort.

Maude checks early promotion, successful promotion, preservation of the selected worker through restart and promotion after abort. The suite explores thresholds 1, 2 and 5 and rejects two deliberately broken specifications. These are finite model checks. The shared transition table and runtime tests provide evidence about the implementation; generated code, port handling and disk_log remain in the trusted execution path.

The controller shadows identical pre-state and input, compares results, and executes the command returned by the rollout policy. On promotion it syncs the selected absolute path, match evidence, ledger state and receipt together before closing the old worker. Recovery uses the recorded selection. Older journal entries remain readable; promotions recorded before match evidence was introduced have no historical count. Keep the immutable executable at its selected path.

Use `ledger_sup:start_link(WorkerPath, JournalPath)` to select a local ledger. The one-argument entry uses the user's application-data directory. Identified requests use `{event, BinaryCommandId, Event, Amount}`. Identical retries return the original receipt; changed input under the same ID returns command_id_conflict. Three-field requests have no retry identity. The append-only journal refuses startup when repair is required. The actual OTP tests cover invalid executables, candidate death while idle, mismatch, live promotion, active-worker death, replay and refusal to repair a damaged journal implicitly.

## Counterexamples and proposals

```sh
racket compiler.rkt --json ledger.json /tmp/ledger-build ledger-policy.rkt
racket layout.rkt --json checkout.json /tmp/checkout.css
racket cegis.rkt --proposer mock --max-iters 4 --policy ledger-policy.rkt candidate.json /tmp/repaired
```

Successful compiler calls print JSON to stdout. Failures print one JSON diagnostic to stderr and exit nonzero. The diagnostic identifies the stage, rule, transition, expression and reason; satisfiable arithmetic counterexamples include concrete ledger inputs. Infeasible constraints have no satisfying assignment.

An external proposer supplied via `--proposer-cmd EXECUTABLE` reads one JSON object containing spec and diagnostic on stdin and writes a replacement spec on stdout. Every candidate passes through the real compiler. The output directory receives verified.json on success. Use `--layout` for layout candidates. The offline mock recognizes the three regression cases. Verification applies to the repaired specification; choosing whether its changed behavior matches product intent remains an authoring decision.

## Deterministic simulation

worker_app.c uses platform.h and the generated pure kernel. platform_posix.c preserves the controller's four-integer input and three-integer output frames. The host owns the real WAL. The simulator links the same worker application and kernel to in-memory frames, virtual time, seeded randomness, a volatile write buffer and durable record bytes.

The DST binary accepts `--seed N --runs R` and `--replay-seed N`. CI runs 2,000 schedules of 64 steps, including candidate faults, retries, promotion, and crashes on both sides of sync. It checks ledger ranges, acknowledged history, retry conflicts, worker selection and refusal to open a partial final record. A failing invariant prints one JSON object with seed, step, fault and invariant. Adding `--selftest-fault` disables the virtual sync and yields a reproducible lost-acknowledgement failure.

Simulation models atomic flush and single-writer restart. It does not qualify physical storage, hardware isolation, distributed fencing, latency, schema-changing upgrades or arbitrary programs. Actual Solo5 HVT/SPT execution through Albatross and FoundationDB are Milestone 3.
