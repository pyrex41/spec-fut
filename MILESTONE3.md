# Milestone 3 implementation sequence

1. Keep existing scalar qualification passing while updating rule diagnostics and shared rollout signal dispatch.
2. Extend the typed core with bounded arrays. Prove transfer conservation and per-cell bounds; use a separate total-supply obligation for deposits. The destination overflow mutant must be satisfiable under the proof domain: if the domain already assumes all nonnegative balances sum to at most INT64_MAX, destination overflow is redundant for distinct-account transfers.
3. Move the generated kernel, reference, transport, controller, journal, oracle and simulator to the same versioned multi-account ABI. Retain legacy journal recovery with an explicit migration.
4. Extend the shared rollout table with mode and version and qualify atomic behavior-changing migration.
5. Add fenced store and Solo5 backend conformance tests.
6. Qualify generated CSS independently and optionally in Chromium.
7. Use the external LLM harness as the authoring loop, with compiler JSON and offline acceptance checks. Preserve the fixed contracts through candidate repairs.

## Progress

- Milestone 2 polish and independent CSS sweep passed; prior offline Nix checks all five passed on Darwin.
- Multi-account typed evaluator and separate object-form specification in progress. Scalar ABI remains available pending migration of runtime adapters. Core bounds tests passed.
- Domain permits independently valid account balances (each within signed-64 range); deposit requires the resulting total supply to fit. Transfer must preserve the exact mathematical total and prove the destination addition safe independently.

### Integrated implementation and qualification

- Canonical ledger.json now has four accounts and typed get/set/sum; legacy scalar spec and binary remain supported. Both transfer guard mutants produced concrete counterexamples (conservation and signed-range), and the corrected candidate compiled.
- 10,000 multi-account transitions matched the concrete oracle, generated LFE and actual supervised native worker in the focused run. Scalar 10,000-transition and crash-recovery qualification also passed.
- Shared T-IR now models equiv/migrate, version and restart; live migration to the stricter v2 policy was qualified with v1 requests during shadowing, promotion receipt replay and actual SIGKILL recovery of v2.
- Both scalar and multi-account simulations passed 2,000 schedules and their disabled-sync fault tests. The latter uses separate v1/v2 compiled worker loops.
- The two-controller stale-epoch test passed, as did PostgreSQL transaction callback conformance. PostgreSQL replaces FoundationDB by user decision.
- Solo5 guest entry point and Ethernet framing passed the mock tender; optional block readback and Linux package qualification are being verified. Durability stays at the host because the guest ABI has no block flush guarantee.
- CSS independent viewport sweep passed. Real browser and Linux build/verification evidence are pending.
- Final complete standalone and Nix checks, package builds and remote publication remain pending.

### Handoff qualification snapshot

Focused checks additionally verified the native ARM64 Linux ASan/UBSan multi-account DST (2,000 schedules), Solo5 ABI mock with block readback on Darwin and ARM64 Linux, the private real PostgreSQL schema/unique-constraint check, and the real Chromium viewport sweep. These are not full Nix checks on Linux. Full current-tree standalone qualification and offline Nix evaluation were still in progress when the user paused the goal. The final edits include bounded POSIX integer parsing, controller event-domain validation and restricting internal execution dispatch to the journal commit path; re-run the entire suite against the published commit. Actual HVT/SPT package linking/execution and all-platform Nix qualification remain unverified.
