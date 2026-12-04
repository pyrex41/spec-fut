# Ledger projection prototype

Run `nix flake check` to qualify the ledger, or `nix build` for the native worker. With Racket, Rosette, Z3, a C compiler, LFE and Erlang on PATH, run `./check.sh` directly.

Each row of ledger.json gives an event name, guard, next balance, next frozen flag and output name. The wire encoding uses the row index for accepted event and output tags and -1 for rejection. Row order is part of the protocol. Inputs come from a trusted adapter using signed 64-bit amounts. State begins at zero with the account unfrozen.

The compiler checks intermediate arithmetic against signed 64-bit limits and each accepted successor against the state invariant before emitting both targets. Rejection preserves state. The controller serializes requests and compares the active worker to the generated BEAM reference. During upgrade the candidate sees the same pre-state and input. After the configured number of matches the controller closes the old port between calls. Before acknowledgement the controller syncs a journal record containing the successor state and result. A replacement controller replays that journal.

The qualification run switches from an unoptimized worker to an optimized worker. It also replays the oracle frames against an ASan/UBSan build (UBSan alone on Darwin 27, where the pinned ASan runtime deadlocks during initialization). It exercises live replacement of equivalent implementations. Schema changes, external effects, hardware isolation and behavior-changing releases require separate protocols and qualification.

The compiler is written in Rosette. Its recursive sequent rules derive a typed term under a path condition. For conjunction, the right premise gains the assumption that the left premise holds. Arithmetic rules ask Rosette to verify signed machine bounds under that context. The transition rule adds the event guard before checking both successor fields. Proof search has a depth limit of 128 and the solver has a 10-second query timeout.

### Authoring a sequent rule

The final argument of `racket compiler.rkt ledger.json out ledger-policy.rkt` selects a trusted Rosette module exporting a list named `rules`. Both the production build and qualification use this interface. The ledger uses the policy module's positive-amount predicate for deposits and withdrawals.

```racket
(define-rule (positive-amount G recur) (list "positive-amount" x)
  ([result <- G (list ">" x 0) 'bool]) => result)
```

Read the premise as “under G, derive that x > 0 is boolean and bind its checked elaboration to result.” After the premises, a rule can include any number of `(verify proposition)` side conditions. Rosette checks each under G before returning the conclusion. Rules use ordered pattern dispatch. Matching a rule commits to its premises. Authors can use Rosette functions in contexts, side conditions and conclusions. Ledger rules return a sort and one core expression. The transition checker independently checks that expression under the actual guard, including intermediate arithmetic. Only core.rkt renders C and LFE. Its evaluator supplies both symbolic proof values and concrete expected results. Qualification starts its 10,000-event interpreter replay with a deposit of seven, then compares each expected result with generated LFE and the supervised C worker. Elaborating a derived operator through checked core terms reuses the existing obligations and emitters. The depth limit applies to recursive judgment calls; arbitrary host code in trusted rules can diverge.

The second rule set in protocol-rules.rkt demonstrates a structural judgment with a changing context. A sequence passes its outstanding transaction tokens from one premise to the next. Commit and abort consume a token. Qualification exercises nested transactions, double consumption and leaked tokens.

The OTP qualification starts the controller under ledger_sup. Before promotion it replays two deterministic candidate faults, a process exit and a divergent response, and checks the active port and ledger state after each. It then acknowledges an identified deposit, advances the ledger, kills the active worker and retries the deposit against the restarted controller. Qualification checks both the original receipt and the later balance.

Use `ledger_sup:start_link(WorkerPath, JournalPath)` to select a local ledger; the one-argument entry uses the user's spec-fut application-data directory. Send `{event, BinaryCommandId, Event, Amount}` for retryable commands. Identical retries return the recorded result; reusing the ID with different input returns `command_id_conflict`. The legacy three-field call persists its result but has no retry identity. Journal replay restores the ledger and receipts; a promotion records the absolute worker path in the same synced record as the triggering event and receipt. Recovery opens that path; deployment must retain the immutable executable. Older journals without a promotion use the configured initial worker. An unclean journal requiring disk_log repair fails startup for operator recovery; the controller does not automatically discard damaged bytes. This single-host append-only prototype retains its full journal and identified receipts and has no compaction or cross-host fencing.

Policy elaboration and core verification run with scoped Rosette verification conditions. Proofs and pruning start from the explicit domain and path assumptions. The interpreter replays the complete checked table; only emission prunes guards proved unreachable.

### Additional Nix targets

`nix build .#checkout` produces CSS from checkout.json. Rosette chooses the largest feasible gap and checks the fit inequality over the declared viewport interval under the assumption that the container fills the viewport. Qualification also changes the viewport to force a different gap and rejects an infeasible layout. This check covers the box model in layout.rkt. Browser rendering, font loading and localization require separate measurements.

The rollout check explores the finite Maude model for a two-match promotion threshold. It requires early promotion to be unreachable and valid promotion to be reachable. The OTP fault replay exercises the concrete port adapter separately. The Maude check describes the abstract policy; it does not establish a refinement theorem for the controller.
