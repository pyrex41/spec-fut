#!/bin/sh
# K-IR trusted-computing-base report (G1-15; G1-DESIGN §12 and Critic S6).
#
#   sh checks/tcb-report.sh [ROOT]        (ROOT defaults to .)
#
# 1. Classification gate. Every .rkt file under ROOT/compiler (test-fixtures/
#    included) must appear in exactly one class of the table below:
#      trusted     K-IR trusted (counted in TCB-K)
#      support     K-IR support (trusted, but outside the 178-line baseline on
#                  both sides; reported separately)
#      trusted-q   Q-IR trusted (counted in TCB-Q; G2-06a)
#      support-q   Q-IR support (trusted, reported separately, not in TCB-Q)
#      checked     checked-untrusted (G2-06a): not counted in TCB-K or TCB-Q;
#                  the row must name its differential and its mutant
#      untrusted   untrusted (output re-checked by a trusted module)
#      spec-source spec source (G2S-06a′): a `specs/*.g2s.shen` DSL module, the
#                  reviewed input whose sha256 is the evidence key (G2S-R4);
#                  evidence input, not code, so never counted in any total
#      out         out of G2 TCB scope: T-IR, layout, test fixtures.
#    An unclassified module, a table row naming a file that does not exist, or a
#    file listed twice fails the run (exit 1). The checks/ harness modules in
#    the untrusted class are named too, and must exist.
#    A `checked` row reads `checked FILE DIFFERENTIAL MUTANT`: DIFFERENTIAL is
#    the path of the check script (or module) that runs the differential, and
#    MUTANT the path of the must-fail mutant it kills (e.g. checks/mutants/M8.patch).
#    A missing field, or a named file that does not exist, fails the run. The
#    named files must be in the kir fileset (flake.nix) in the same commit, or
#    the run fails closed with MISSING (§0.5 fileset rule).
#    G2S-06a′ (G2S-DAG Rev1, Critic C8; G2S-R2): the gate also covers every
#    .shen and .rktd file anywhere under ROOT (only .git is pruned; checks/,
#    specs/, lang/ and every other directory included). Each must appear in
#    exactly one class, like a compiler module: kernel and oracle files use the
#    `checked FILE DIFFERENTIAL MUTANT` row, `specs/*.g2s.shen` modules use
#    `spec-source`, experiments use `out`. A `spec-source` row naming any other
#    path fails the run. The kir fileset takes every .shen/.rktd in the tree
#    (fileFilter over the flake root), so a tracked file the table does not
#    name is seen inside the sandbox and turns kir red. Which class kernel files
#    may take (checked vs trusted) is gate R-TCB; this gate only enforces that
#    each file has exactly one row.
# 2. Report. Per module: raw `wc -l`, and the lines outside top-level
#    `(module+ test` forms (a top-level form starts with "(" in column 0), with
#    the non-blank, non-comment part of those. Then the like-for-like compare
#    against the 178-line baseline.
#
# Baseline, measured at 4fa3461 (G1-DESIGN §12; derivation recorded in the
# G1-15 evidence):
#   core.rkt:13-60      eval-core          48
#   core.rkt:62-81      render-core        20
#   compiler.rkt:13-70  checked-ledger     58
#   compiler.rkt:72-103 compile-ledger     32
#   sequent.rkt:5-24    discharge/expect   20   (term, hi, lo, diagnostic-vars,
#                                                discharge, expect)
#   total                                 178
# The after side counts the same sequent.rkt region (from `(struct term` to the
# end of `(define (expect`), measured, plus the non-test lines of every trusted
# module: the successors of eval-core/render-core/checked-ledger/compile-ledger.
# It counts whole module bodies (requires, comments, CLI) where the baseline
# counted function ranges, so it overcounts the after side, never under.
# The support class was trusted at 4fa3461 too and is outside the 178 on both
# sides; its whole-file baseline sizes at 4fa3461 are listed for comparison.
# compiler/kir-rules.rkt was compiler/ledger-rules.rkt until G2-09 (renamed,
# same rules); its 40 is the ledger-rules.rkt size at 4fa3461.
#
# G2-04 (tier-1 cuts; MAP-CODE §4, G2-DESIGN §7.2 step 1). The successors of
# checked-ledger/compile-ledger are now kir-verify.rkt and kir-compile.rkt (the
# pipeline order: verify, specialize, translation-validate, lower the validated
# residuals; artifacts computed in memory). compiler.rkt is the untrusted CLI
# driver: it writes kir-compile's artifacts verbatim, plus evidence nothing reads
# back for soundness (the .rir print, obligations.json, timing); the kir
# fixtures re-check the written files (tv-test: kernel.c and <module>.erl equal
# the lowerings of the re-read .rir; erl-lower-test; pe-c-test) and the ledger
# goldens pin the behaviour. The checked-ledger shim stays in the driver; it is
# only filter-over-kir-verify for checks/oracle.rkt. obligations-report.rkt is
# the obligations.json formatter, out of kir-tv.rkt: evidence only, after
# kir-tv's checks. test-fixtures/residual-reader.rkt is the residual reader, out
# of residual.rkt: no compile path parses a residual. core.rkt is folded into
# kir-verify.rkt (concrete-tree?) and deleted. Every cut leaves the emitted
# bytes unchanged.
#
# G2-38 (TCB step 4; G2-DESIGN §7.2, Critic C13). compiler/lower-erl.rkt is
# classed `checked`, as its own header says (untrusted: its output is checked).
# G1-DESIGN §12 listed it as trusted, and until G2-38 it was counted trusted
# here. Its differential is checks/check-ledger.sh (the `ledger` check): erlc
# -Werror over the emitted ledger_ref.erl and ledger_ref_v2.erl, then the
# Erlang replay of the v1 and v2 oracle corpora (oracle.terms, pinned by the
# ledger goldens) through step/N. Its mutant is checks/mutants/M8.patch (`le`
# printed as Erlang `<`), killed in g1-mutants by that replay (erl replay_v1)
# and by ledger_ctl's active_divergence stop. This is the [P] step-4 accounting
# move: R-TCB ratifies `checked` membership, and reverting it is this one table
# row. lower-c.rkt and lower.rkt stay trusted (UB-freedom rests on lower-c's
# faithfulness to the validated residual; MAP-CODE §4).
#
# G2-37 (G2-DESIGN §7.2 step 3, Critic C13). The contract obligations
# (conservation, total-supply, inductive-supply) move verbatim out of
# kir-verify.rkt, and the signature's contract rules (at most one conserved
# field, its delta an input, the coefficient table, each row's contract in it)
# and the accessors sig-conserved / sig-contract-coefficient move verbatim out
# of kir-sig.rkt, into the obligation plugin compiler/kir-contracts.rkt, class
# support. kir-verify calls its check-contracts! right after parse-signature
# (kir-sig cannot: it is in the emitters' import closure and the plugin is
# not); kir-sig keeps the shape of the `contracts` and `conserved` keys. The
# lines are still trusted: kir-verify discharges every proposition the plugin
# builds, and checks/check-mutations.rkt (ledger) fails if the conservation one
# is dropped. TCB-K and the like-for-like "after" side shrink by
# reclassification only, not by removed code. The kir-verify lines sat inside
# checked-ledger, i.e. inside the 178 baseline, so unlike the other support
# rows this one is NOT outside the baseline on both sides; its 4fa3461
# whole-file size is 0 (the module did not exist).
#
# G2S-00 (G2S-DAG row G2S-00). The pinned Shen toolchain: nix/shen-jit.nix (the derivation and
# its kernel/seed assertions), nix/thorn-run.sh (the G2S-R5 THORN runner) and their checks,
# checks/check-g2s-toolchain.sh and checks/check-g2s-thorn.sh, are `untrusted`: no Shen or THORN
# leg raises a status in G2 (Shen execution is a checked oracle, THORN is supporting), and every
# leg is re-judged by the G2S-R1 sentinel rule. They count in neither TCB-K nor TCB-Q. The
# check scripts embed their probe Shen as heredocs, so no `.shen` file lands here (G2S-R2).
#
# A trusted like-for-like total above 800 lines prints a FLAG line (G1-DESIGN
# §12: reviewers push back above about 800). It is a report, not a failure.
#
# G2 headline (G2-06a; G2-DESIGN §7.3, Critic C9/C13/C15), printed first:
#   TCB-K    = non-blank non-comment non-test lines of the `trusted` rows plus
#              the raw sequent.rkt discharge/expect region (the G1 "1236
#              code-only" figure, computed the same way);
#   TCB-Q    = non-blank non-comment non-test lines of the `trusted-q` rows;
#   combined = TCB-K + TCB-Q.
# Each is printed next to its baseline, measured at 75554b7 (g1-integration
# after G2-00, the first measurement with Q-IR counted), and the delta from it.
# Every G2 growth figure is current minus this baseline. No ratio to the G1
# figure is printed, and no budget is enforced: the budget is gate R-TCB.
#
# G2S-01 (G2S-DESIGN §1.1, §2.6): the construct table lang/g2s-constructs.rktd
# is reviewed data, classed `checked`: its differential is the bidirectional
# coverage report compiler/lang/g2s-coverage.rkt (every row cites a ratified
# source; every ratified construct, field and amendment has a row) and its
# mutant checks/mutants/CV-1.patch (delete the port legacy-phase row), killed by
# that module's test submodule in kir. Being .rktd, all its non-blank,
# non-comment lines count in the checked total. The table reader/validator
# (g2s-table.rkt), the coverage report and the generators (g2s-gen.rkt) are
# support, new at G2S-01 (baseline 0): none is counted in TCB-K or TCB-Q.
#
# G2S-03 (G2S-DESIGN §1.1 table, §2.4): the Shen kernel lang/shen/kernel/*.shen is `checked`
# (Shen typing is an early filter, never evidence). Each row's differential runs in the `g2s`
# flake check and its mutant is killed there (g2s-kx.rkt --suite mutants, which applies every
# G2S-03 patch to a scratch copy): values.shen by kernel-sound.rkt (KS-1; KS-2 targets the
# generator), terms.shen by the KX corpus (KX-1; also KX-2, EM-LP1), int64.shen by the limb
# differential against Racket exact integers (SM-0), text.shen by the UTF-8 differential (TXT-1),
# printer.shen by the canonical-printer differential against sir-canonical (PR-1), forms.shen
# (the form macros, incl. defn) by the KX corpus (DF-1; SG-1 targets g2s-decl.rkt). The
# rule-soundness enumerator, the declaration generator and the KX runner are support (baseline
# 0). The KX corpus, its labels and the closed K12 fixture are test data (`out`). Nothing here
# is counted in TCB-K or TCB-Q.
# G2S-03c (DECIDE ruling 2026-12-10): terms.shen gains the DML-write, read-page, page/keyset/order,
# map, link-header and respond-header rules and forms.shen their macros; both stay `checked` with
# the same rows (kernel-sound obligations + KS-1 over every new rule; the KX twins; the mutants
# KX-3/KX-4/KX-5 killed by the KX suite). g2s-decl.rkt (column lists, page-row and page-query facts,
# cursor-ty) and kernel-sound.rkt (the reference meanings) stay support. The new KX cases are `out`.
# G2S-03c rev 2: forms.shen's DML macro resolves assign/touch values in-scope-first (op inputs and
# body binders) and leaves a statement with unknown trailing clauses unexpanded; still `checked`
# (KX twins upd-vshadow/upd-lshadow/upd-opt/del-touch; mutants KX-6/KX-7/KX-8 killed by the KX suite).
# G2S-03c rev 3 (DECIDE ruling 2026-12-10b): forms.shen's DML macro REJECTs a bare name that is both a
# column and in scope (g2s.dml.ambiguous-name, no rule), adds (col C)/(arg X), and respond accepts only
# one headers and one serialize clause; g2s-decl.rkt emits (qpage T) only when (page (row T)) agrees
# with the keyset's single `from`. Classes unchanged (forms/terms `checked`, g2s-decl support). KX
# twins upd-where-ambig/upd-*shadow-col/arg/upd-colref/page-rowtable/page-respond; mutants KX-6
# (rewritten: column-first restored), KX-9 (in-scope-first), KX-10 (read-page (qpage T)), KX-11 (map
# (prow T)) killed by the KX suite. The new KX cases are `out`.
# G2S-03c rev 4: forms.shen collects the (on (sql-err S) ARM) binder S as a body binder (a DML in an
# on-arm with a column S REJECTs a bare S), and renames the map row binder to a fresh symbol inside
# its body (no capture by an op input or body binder of the same name). g2s-decl.rkt's page-row-table
# holds the ruled (page (row T)) agreement decision; it stays support, as the generator of the column
# typing rules already is. Mutants KX-12 (on-arm binder not collected; upd-errshadow-fail/-ins-fail),
# KX-13 (map binder not hygienic; page-maphyg-fail/-res-fail) and KX-14 (g2s-decl.rkt page-row-table
# ignores the agreement; page-rowtable-fail) are killed by the KX suite. The KX cases upd-shadow-pass,
# upd-vshadow-pass and upd-lshadow-pass (relabelled fail in rev 3) are renamed *-ambig-fail. The new KX
# cases are `out`.
# G2S-03b stage b-kir (G2S-DAG row G2S-03b): g2s-kx.rkt --suite kir compares the Shen leg against
# kir-sig (G2-13) on the twins of lang/shen/kx/kir/twins.rktd (test data, `out`); kir-sig is the
# verdict oracle, run in-process. g2s-decl.rkt gains kir-sig's type-table judgments on the DSL
# spelling (an ill-formed int/newtype/enum/enum-open declaration gets no facts) and stays support,
# as the generator of the typing instances already is. Mutants KIR-1/KIR-2 (g2s-decl, permissive and
# strict) and KIR-3 (kir-sig, the oracle side) are killed by suite kir. kir-sig.rkt is unchanged
# and stays trusted. Nothing here is counted in TCB-K or TCB-Q.
# G2S-03b stage b-q: g2s-kx.rkt --suite q compares the Shen leg against q-rules (G2-20) on the twins
# of lang/shen/kx/q/twins.rktd (test data, `out`); q-rules' check-query-policy is the verdict oracle,
# run in-process. forms.shen (checked, unchanged row) gains the disagreements the twins found: the
# left-join ON reads the right alias as (row T) through a variable no name reaches, and a select
# with no field or a repeated field name, or a query with a repeated parameter, has no rule. Mutants QX-1/QX-2/QX-3 (forms.shen), KX-1/KX-2
# (terms.shen, permissive and strict) and QM-28 (q-core, the oracle side) are killed by suite q.
# q-rules/q-core are unchanged. Nothing here is counted in TCB-K or TCB-Q.
# G2S-03b stage b-eff: g2s-kx.rkt --suite eff compares the Shen leg against effect-sig and
# protocol-rules (G2-29) on the twins of lang/shen/kx/eff/twins.rktd (test data, `out`): dsl-read's
# port forms through effect-sig's sir->ports and check-port-records, then each twin's token program
# through check-protocol, in-process, are the verdict oracle. terms.shen (checked, unchanged row)
# gains the disagreement the twins found (EM-01): a post-commit emit needs the new phase `post`, out
# right after an outermost commit (protocol-rules' `committed`), so one before any commit has no
# rule; kernel-sound.rkt (support) gains the reference meaning of post. Mutants EM-LP1 and EFX-1/EFX-2
# (terms.shen, permissive and strict) and EM-LP1-rkt (protocol-rules, the oracle side) are killed by
# suite eff. effect-sig/protocol-rules are unchanged. Nothing here is counted in TCB-K or TCB-Q.
# G2S-03b stage b-op: g2s-kx.rkt --suite op compares the Shen leg against op-elab (G2-34) on the
# twins of lang/shen/kx/op/twins.rktd (test data, `out`): dsl-read's S-IR through op-elab's
# op-check-forms, in-process, is the verdict oracle. op-elab.rkt (support) gains op-programs-forms
# (its token programs without the phase judgment), against which the suite checks suite eff's
# hand-translated token programs. The Shen kernel is unchanged. Mutants OPX-1/OPX-2 (terms.shen,
# permissive and strict) and EM-03op (op-elab, the oracle side) are killed by suite op. Nothing
# here is counted in TCB-K or TCB-Q.
#
# G2S-02 (G2S-DESIGN §1.1, §1.2): the lint compiler/lang/g2s-lint.rkt is support, new at
# G2S-02 (baseline 0), as G2S-DESIGN §1.1 classes it. It reads module bytes and the construct
# table and reports findings; it carries no meaning (dsl-read and the Racket judgments decide),
# so it counts in neither TCB-K nor TCB-Q. Its fixtures live in its test submodule.
#
# G2-29 (G2-DAG row G2-29): compiler/effect-sig.rkt is `support` (the effect-port judgment and
# its request-slot obligation plugin, called by kir-verify; protocol-rules.rkt, support, gains the
# SQL/savepoint/emit tokens). The EM must-fail runner checks/check-em-mutants.sh is `untrusted`;
# its test module compiler/test-fixtures/effect-sig-test.rkt and the sample ports
# compiler/test-fixtures/ports-sample.{json,g2s.shen} are test input (`out`).
# G2-34 (G2-DAG row G2-34 [CRITIC-PATCH C4]; G2-DAG-PG KEEP): compiler/lang/op-elab.rkt is
# `support` (new, baseline 0): the op elaborator (statement list -> op machine) and its static
# judgments (scope, error cases, port calls, EM-03 at the use site, the emit-token <-> request-slot
# link, the dry-run commit -> rollback rewrite, the sql-snapshot judgment, err-cooccur through
# q-rules), judged over every flag valuation. It interprets nothing and no trusted module requires
# it. q-rules.rkt (support-q) gains err-cooccur (QM-19, killed by the q-rules units in q-mutants).
# QM-48, EM-03op, OE-SLOT1, OE-DRY1 and QM-19op (op-elab.rkt; the on-arm binder is cause-only) are
# killed by its unit tests in check-em-mutants.sh. TCB-K and TCB-Q do not move.
# G2S-11 (G2S-DAG row G2S-11): specs/c7-shaped.g2s.shen is the first `spec-source` row (the
# synthetic C7 module; evidence input, never counted). The language examples' controls,
# lang/shen/kx/doc/controls.rktd, and the C5 example lang/shen/kx/doc/c5-list.g2s.shen are test
# data (`out`). g2s-decl.rkt (L4.2 under the M1a column provision) and g2s-kx.rkt (--module,
# suite doc) stay support; nothing here is counted in TCB-K or TCB-Q.
#
# G2-30a (G2-DAG row G2-30a; Critic C9, C13): compiler/codec-ref.rkt, the codec reference part 1
# (text attributes, wire serializers, request rules, cursor codec, decode policies; G2-30b: the
# collation key text-key = intern(q-coll key_c), no second key function), is `checked`: its
# differential is checks/check-codec.sh (the `codec` flake check: the PHP 8.2 fixture leg, the
# codec-attrs leg against MySQL 8.0.46 under S0, and the codec-key leg, key equality == MySQL `=`
# under the column collation over checks/codec/key-corpus.tsv) and its mutant
# checks/mutants/QM-46.patch (byte counted as char), killed there with QM-47, VT17-F2 and QM-22. Not counted in TCB-K or TCB-Q. checks/codec-diff.rkt, the harness that compares
# the codec with PHP's and MySQL's outputs, is untrusted.
# G2S-04a (G2S-DAG row G2S-04a; G2S-DESIGN §1.1, §2.3, §2.6): the Racket reader
# compiler/lang/dsl-read.rkt (bytes -> S-IR, the start of the meaning, G2S-DESIGN §2.1) is
# `checked`, as R-TCB (ratified 2026-12-08) admits for meaning-bearing code: its differential is
# G-READ (g2s-kx.rkt --suite gread, run by `g2s`) and its mutant RD-1 (RD-3, RD-7 also). The Shen
# reader lang/shen/kernel/sir.shen is `checked` with the same differential and mutant RD-2. The
# Shen bridge compiler/lang/shen-bridge.rkt is `untrusted` (every Shen leg is re-judged by its
# G2S-R1 mapping; SB-1..3 run live in suite bridge). The reader-edge module
# lang/shen/kx/gread/edge.g2s.shen is test input (`out`). None is counted in TCB-K or TCB-Q.
# G2-19 (G2-DAG row G2-19, Critic C9: q-import checked): compiler/q-import.rkt, the typed import of
# the MySQL DDL schema (schema.json format) and the L4.2 judgments g2s-decl.rkt uses, is `checked`.
# Its differential is checks/check-q-import.sh (run by checks.db-sandbox): the source DDL, rendered
# from the raw JSON by checks/q-import-diff.rkt (untrusted harness), is loaded into the sandbox
# MySQL and every imported column fact must equal information_schema.COLUMNS. Its mutant is
# checks/mutants/QI-1.patch (one nullable flag flipped), killed by that differential, which also
# kills the 0900 control checks/mutants/QI-0900.patch (a harness patch). Its fixture is
# compiler/test-fixtures/q-import-schema.json (synthetic; the v3 schema stays out of the repository,
# G2-DAG §0.8). q-schema.rkt (trusted-q) is unchanged: TCB-Q does not move. The `checked` class
# covers the column facts only: q-import's key facts (primary, unique, FK incl. ON DELETE) and
# defaults are UNCHECKED (no differential, no mutant) until the row that consumes them (G2S-07 /
# G2-27) adds both.
# G2S-04b (G2S-DAG row G2S-04b): dsl-read.rkt gains S-IR -> typed core (stays `checked`; second
# differential g2s-kx.rkt --suite core, mutants RD-4, RD-5, DV-1). The fixture
# lang/shen/kx/gread/ledger-core.g2s.shen is test input (`out`).
# G2S-05 (G2S-DAG row G2S-05): sir-eval for machines, lang/shen/sir-eval/machine.shen, is a `checked`
# test oracle (G2S-DESIGN §1.1; no Shen result raises a status): its differential is L0
# (g2s-kx.rkt --suite l0: byte-equal to the golden-pinned oracle-expected of ledger v1 and v2) and its
# mutant SM-1 (SM-0F also; the reverse M1 is caught by it). specs/ledger.g2s.shen is `spec-source`.
# compiler/lang/l0-kstep.rkt (k-step D-conc over dsl-read's typed core, L0's second leg, EL-1) is
# `untrusted`: its output is compared with the goldens. None is counted in TCB-K or TCB-Q.
# G2S-06′a (G2-DAG-PG row G2S-06′a): sir-eval for queries and DML, lang/shen/sir-eval/q.shen, is a
# `checked` test oracle: its differential is L2 (g2s-kx.rkt --suite l2: q-interp under Q-conc on the
# q-oracle DB and the NULL, contains, strict, lock and transaction corpora) and its mutant SM-3 (SM-4,
# SM-5 also; the reverse QM-00 is caught by it); DX (suite dx, mutant DX-1) checks native defns
# against machine.shen, which gains min2/max2. compiler/lang/l2-diff.rkt (the Q-IR -> DSL translator
# and expectation writer) is `untrusted`: its output is compared, never believed.
# lang/shen/kx/l2/skips.rktd (the pinned cases without a DSL spelling) is test data (`out`). None is
# counted in TCB-K or TCB-Q.
# G2S-06′b (G2-DAG-PG row G2S-06′b): no new file is classified. q.shen (still `checked`, row mutant
# SM-3) gains order, keyset and aggregates; its L2 differential adds the pagination and aggregate
# corpora (checks/qpage, checks/qagg) and the further mutant SM-K1 (the keyset NULL-tail step).
# G2S-07 (G2S-DAG row G2S-07): sir-eval for ops, lang/shen/sir-eval/op.shen, is a `checked` test
# oracle: its differential is L3 (g2s-kx.rkt --suite l3: byte-equal to the test-only stepping loop
# compiler/lang/l3-loop.rkt over specs/c7-shaped.g2s.shen as-is and under dev-4224, whose Req trace
# is checked to be a path of op-elab's op machine) and its mutant SM-6 (EL-3, on op-elab, is caught by
# the machine walk). compiler/lang/l3-loop.rkt (the stepping loop and the fg-f4 trace translator) is
# `untrusted`: its output is compared, never believed. lang/shen/kx/l3/skips.rktd (the pinned traces
# not replayed) is test data (`out`). The emit-token <-> request-slot link on K-IR rows (RATIFY W5) is
# in effect-sig.rkt (support, 0): kir-verify.rkt is unchanged, so TCB-K is unchanged. op-elab.rkt
# (support) gains the K8 err-phase rule. None is counted in TCB-K or TCB-Q.
# G2S-08′ (G2S-DAG row G2S-08, G2-DAG-PG row G2S-08′): compiler/lang/inv-x1.rkt (the invariants'
# elaboration from dsl-read's S-IR: queries to Q-IR, the op run symbolically under q-interp's Q-sym, the
# claim reading, obligations through legacy-cite's citation and evidence) is `checked`: its
# differentials are g2s-kx.rkt --suite inv (X2: the elaborated Q-IR equals the L2-validated twins;
# INV-M1 is killed there) and --suite l3 (X3: its claim reading equals inv.shen's on every L3 pre/post
# pair), its mutant checks/mutants/INV-M2.patch (implies read as and). lang/shen/sir-eval/inv.shen (the
# Shen reading of the claims) is `checked`: differential X3, mutant INV-S1. lang/shen/kx/inv/*.rktd (the
# verdict table and the tenant-param index fact) are test data (`out`). legacy-cite.rkt (checked)
# exports its evidence function, no other change. None is counted in TCB-K or TCB-Q.
# G2S-08′ review: the op semantics in inv-x1.rkt (sym-run / run-op, which every PASS-bounded rests
# on) has its own differential, g2s-kx.rkt --suite x1op (X1-OP): every L3 case of as-is, dev-4224 and
# dev-4228-fix, and of as-is and dev-4228-fix with the tenant's name index, through run-op with each
# draw pinned to the case at its own draw site, its outcome (status, tag, post rows, counters, DML
# reached, emits) equal to compiler/lang/l3-loop.rkt's. Its mutants INV-M6 (no rollback at a
# response; the row's mutant), INV-M7 (no tenant-param unique check) and INV-M8 (identity counter not
# advanced) are killed there. INV-M1 (X2) and INV-M2 (X3) cover the query elaboration and claim reading.
# G2S-05b (RATIFY "Orchestrator ruling: G2S-05's L1 leg", step A): machine.shen (still `checked`, row
# mutant SM-1) gains typed values and a typed-frame reader; its further differential is L1 (g2s-kx.rkt
# --suite l1: byte-equal to k-step D-conc on the erased frames, decoded with the elaborator's dec), where
# SM-1 is also killed and EL-2 (kir-rules enum codes in string order) turns the K-IR leg red.
# specs/typed-rp.g2s.shen (the L1 fixture typed-rp, shape_typed restricted to reset and peek) is
# `spec-source`. compiler/lang/l1-kstep.rkt (the K-IR leg: the independent frame encoder, k-step, dec)
# is `untrusted`: its output is compared, never believed. dsl-read.rkt (checked) gains typed machines
# (surface rows for kir-rules; suite l1's identity check is a further differential). None is counted
# in TCB-K or TCB-Q.
# G2S-04c (G2S-DAG row G2S-04c): no new file is classified. Suite ledger is added to g2s-kx.rkt
# (support) and its must-fail checks/mutants/LG-1.patch (and LG-2.patch, G2S-04cf) edits specs/ledger.g2s.shen (spec-source,
# unchanged); dsl-read.rkt's `checked` row gains suite ledger as a further differential.
# G2-20 (G2-DAG row G2-20, Critic C14, C18): 3VL and nullable columns. Trusted-q growth is in
# q-interp.rkt (the Kleene connectives, NULL lifting, `in`, is-null/not-null, left-join),
# q-core.rkt (typing with derived nullability, nullable Q-sym cells, the renderer's IS NULL /
# IN / LEFT JOIN / nullable DDL) and q-schema.rkt (not_null false admitted). The static bans
# no-is-null-on-not-null and no-zero-date-literal are q-rules.rkt (support-q). The NULL corpus
# checks/qnull/*.json is test input (`out`); its differential runs in checks.query (SQLite),
# checks.postgres (PostgreSQL) and checks.q-mutants (QM-01, QM-02, QM-27, QM-28).
# G2-21′ (G2-DAG-PG row G2-21′; Postgres-first, RATIFY 2026-12-11): the SQL renderer moves out of
# q-core.rkt (trusted-q) into compiler/q-render.rkt, class `checked`: its differential is
# checks/check-postgres.sh (checks.postgres: Q-conc == PostgreSQL == SQLite on queries.json and the
# NULL corpus, and the typed round trip of the q-import fixture with probes and CHECK set derived
# from q-import alone by checks/pg-typed-diff.rkt, untrusted), its mutant checks/mutants/QM-10p.patch
# (QM-10′, int unsigned rendered integer with no __range CHECK). The dialect record keeps pg and
# sqlite. q-compiler.rkt (trusted-q) gains the --pg-typed driver; q-rules.rkt (support-q) gains
# no-int-slash (QM-29). TCB-Q falls by the renderer's lines. checks/lib-s0-pg.sh (S0-pg) is a
# script of the postgres check, like checks/lib-s0.sh, and is not a classified module.
# G2-28′ (G2-DAG-PG row G2-28′; Critic C14, C16, C17): compiler/legacy.rkt, the legacy-row contract
# (row checkers over OUTFILE-shaped source dumps through codec-ref's decode policies, and PG
# constraints for the row-local entries), is `checked`: its differential is checks/check-postgres.sh
# Part L (audit counts and decoder outcomes equal the hand labels of checks/legacy/seed.tsv, and the
# schema-enforced leg on PostgreSQL 19), its mutant checks/mutants/QM-12.patch (U not counted;
# QM-12b and LR-M are killed there too). Its 3VL runs in q-interp (q-dom run-q-conc); its keys are
# q-coll's coll-key. checks/legacy-audit.rkt is `untrusted`; the contract and seed are `out`.
# TCB-K and TCB-Q do not move.
# G2-35′ (G2-DAG-PG row G2-35′; Critic C1, C3, C9): audit-gated citation. compiler/legacy.rkt
# (checked, unchanged row) gains the in-SQL / row-local classifier, with a second differential (the
# hand labels of checks/legacy/classify.json, check-postgres.sh Part C) and mutant LR-M2.
# compiler/legacy-cite.rkt (cumulative minimisation re-verified with the cited set under q-interp's
# Q-sym, evidence status schema-enforced / audit-bound / UNKNOWN, obligation levels) is `checked`: its
# differential is check-postgres.sh Part C (checks/legacy/obligations.json's hand labels, and PGS-1
# against the PostgreSQL catalog), its mutant checks/mutants/LR-M3.patch (drop-one citation; PGS-1 is
# killed there too). checks/legacy-cite-diff.rkt is `untrusted`; the fixtures are `out`. TCB-K and
# TCB-Q do not move.
# G2-23′ (G2-DAG-PG row G2-23′): DML error classes with post-state on PG. Trusted-q growth is
# q-interp.rkt's concrete DML (q-dml: insert/update with set-valued SqlErr over the strict-mode
# preconditions, statement atomicity, key and FK checks; q-tx: fail / continue transactions, A6),
# the meaning the strict corpus compares PG against (+209 code lines, 1427 -> 1636, within the 25%
# ratchet and TCB-Q <= 2000). compiler/sql-classes.rktd (class -> MySQL codes, PG SQLSTATE and
# constraint suffix) is `checked`: differential checks/check-postgres.sh (the strict corpus
# checks/qstrict and the env rows against PG's condition names), mutant checks/mutants/SC-1.patch.
# q-render.rkt (checked, unchanged row) gains the __bmp/__date CHECKs, named keys, DML rendering
# and the savepoint transaction script (add/sub operands cast to numeric, exact as q-interp), with
# new mutants QM-06, QM-40p and PGA-1 killed by the same differential. q-rules.rkt (support-q) gains no-div-in-dml (QM-32) and unsigned-arith-proved
# (QM-33). checks/qstrict.rkt is an untrusted harness (like pg-typed-diff.rkt); the corpus
# checks/qstrict/*.json is test input (`out`).
# G2-40′ (G2-DAG-PG row G2-40′): q-interp.rkt (trusted-q) gains q-tx-locks: `lock` as a value
# (0 busy, 1 acquired or re-entered; NULL unreachable on the target), int4 template keys with a
# declared range, the outermost lifetime with counted re-entry, op savepoints, other sessions as
# an input; q-tx is its lock-free projection. q-render.rkt (checked, unchanged row) gains the
# PostgreSQL lowering (q_lock: session-level pg_advisory_lock under a LOCAL lock_timeout, 55P03 ->
# 0, the timeout restored on both paths; release after the outermost end; SQLite refused) with
# mutants QM-39p, LT-1 and LK-X killed by the lock corpus in check-postgres.sh (QM-37p and QM-38
# for q-interp too). checks/qstrict.rkt (untrusted) gains lock-render; checks/qlock/corpus.json is
# test input (`out`).
# G2-22b′ (G2-DAG-PG row G2-22b′; erratum E-12): collation on PostgreSQL. compiler/coll-pg.rkt is
# `checked`: it generates fg_key_<c> from q-coll (coll-char-weight, coll-pad?), its differential is
# checks/check-postgres.sh (through checks/check-pg-coll.sh and checks/pg-coll-diff.rkt, both
# untrusted: the total cross-check against q-coll coll-key, no_ctl ordering, the collation corpus
# checks/qcoll/*.json (`out`) Q-conc == PostgreSQL, dup-key on __k) and its mutant
# checks/mutants/CP-1.patch (one perturbed entry). Trusted-q growth: q-schema.rkt (a text column's
# collation and domains, the text:<c> type), q-core.rkt (typing of collated text and `collate`),
# q-interp.rkt (`collate`, the comparison's collation), q-dom.rkt (key_c per collation: Q-conc
# coll-key, Q-sym an uninterpreted key), q-compiler.rkt (PG only for a collated schema). q-rules.rkt
# (support-q) gains coll-explicit, opaque-store, ascii-required, coll-fixpoint-step (QM-11p, QM-30,
# QM-31, CP-4, CP-5). q-render.rkt
# (checked) renders <col>__k, keys over it and key comparisons (QM-05, QM-44 on the corpus).
# Stacked on G2-23′ (b7aa4dd): TCB-Q 1636 -> 1714 (+78 code lines, within the 25% ratchet and
# TCB-Q <= 2000); TCB-K does not move.
# G2-26′ (G2-DAG-PG row G2-26′; G2-DESIGN §3.8): the restricted `contains`. Trusted-q growth:
# q-coll.rkt coll-contains? (the no-pad weight-window matcher; coll-char-weight stays in q-coll),
# q-dom.rkt (contains_c: Q-conc coll-contains?, Q-sym one uninterpreted function per collation with no
# key_c congruence), q-interp.rkt (the `contains` arm, NULL -> U), q-core.rkt (typing). q-rules.rkt
# (support-q) gains like-param-refined (QM-34) and the QM-16 units; q-render.rkt (checked) renders
# strpos over the two keys, differential the collation corpus (checks/qcoll, `out`), mutant
# checks/mutants/QM-16b.patch. TCB-Q 1739 -> 1759 (+20 code lines, within the 25% ratchet and
# TCB-Q <= 2000); TCB-K does not move.
# G2-24′ (G2-DAG-PG row G2-24′): order-by, limit and keyset. Trusted-q growth: q-interp.rkt (order-top:
# rank over a total order, keyset cursor filter, row-expand = SQL's row comparison), q-core.rkt
# (their typing, top-level walkers), q-schema.rkt (the enum type), q-dom.rkt (le_c at enum and
# collated types), q-compiler.rkt (no `opt` on an ordered query). q-rules.rkt (support-q) gains
# no-offset-literal (QM-26) and order-total (derived uniqueness, keyset-total QM-13,
# limit-needs-total-order QM-23, the keyset lemma per keyset). q-render.rkt (checked, unchanged row)
# renders ORDER BY with explicit NULLS FIRST/LAST, the keyset successor predicate (PG row form) and
# native enums; its differential grows by checks/check-pg-page.sh and checks/qpage.rkt (untrusted;
# corpora checks/qpage/*.json `out`; pin checks/golden/explain-pg.txt) with QM-07, QM-20a-d, QM-08p
# (and QM-35 on q-dom.rkt). Stacked on G2-26′ (f7fafb2): TCB-Q 1759 -> 1874 (+115, 6.5%, under the 25%
# ratchet and TCB-Q <= 2000); TCB-K does not move.
# G2-39′ (G2-DAG-PG row G2-39′): transaction semantics on PG. Trusted-q growth is q-interp.rkt's
# identity counter (a draw on every attempt, kept on rollback and at an op savepoint's rollback-to),
# column defaults, the per-statement db_clock, changed-rows `affected` with last-id, update-dirty
# and touch (A7, C6, C7, C19); q-tx-locks carries them (q-tx is its lock-free projection). q-render
# (checked, unchanged row) gains identity/default DDL, setval, the separate identity draw, the
# changed-rows wrapper and the dialect record's isolation; q-rules (support-q) applies its DML
# judgments to update-dirty. New mutants QM-41, QM-42 (q-interp), QM-49 and PGI-1 (q-render) are
# killed by checks/check-postgres.sh on the transaction corpus checks/qtx/*.json (`out`), run by the
# same untrusted harness checks/qstrict.rkt. Stacked on G2-24′ (5eb49bd): TCB-Q 1874 -> 1932 (+58,
# 3.1%; ratchet 25%, cap 2000); TCB-K does not move.
# G2-25′ (G2-DAG-PG row G2-25′): aggregates. Trusted-q growth: q-interp.rkt (the `group` form: count,
# count-col, sum, min, max over a key_c group or the whole input, dependent columns; group-cols), q-core.rkt
# (its typing, group-concat declared unsupported, the walkers). q-rules.rkt (support-q) gains fd-group
# (QM-24) and enum-agg-order (QM-36). q-render.rkt (checked) renders the group (DEPS in the GROUP BY);
# its differential grows by checks/check-pg-agg.sh (untrusted; corpus checks/qagg/*.json `out`; the
# 42803 leg). Stacked on G2-39′ (d850454): TCB-Q 1932 -> 1989 (+57, 2.9%, under the 25%
# ratchet and TCB-Q <= 2000); TCB-K does not move.
#
# Q-IR classification (G2-06a), first counted at 75554b7:
#   q-core.rkt      trusted-q  typing, bag equivalence, NI over the schema's
#                              declared context key (G2-27; was tenant NI); SQL
#                              rendering until G2-21′ (now q-render.rkt, checked). Until G2-05 it also held both Q-IR
#                              evaluators (symbolic eval-krel and the concrete
#                              oracle eval-q-concrete); the whole module is still
#                              counted
#   q-interp.rkt    trusted-q  G2-05: the one Q-IR interpreter (the meaning of a
#                              query) and the column/join/projection resolution
#                              it shares with q-core's typing and renderer;
#                              parametric in (fixpoint, key_c, le_c, contains_c,
#                              dedupe). checks/check-q-single-semantics.sh
#                              (QM-18, run by `query`) keeps it the only one
#   q-dom.rkt       trusted-q  G2-05: its two domains, Q-sym (the proofs) and
#                              Q-conc (the differentials' oracle), i.e. the
#                              instances of those five parameters
#   q-schema.rkt    trusted-q  schema facts the proofs rely on (G2-20: nullable
#                              columns admitted; a tenant key stays NOT NULL)
#   q-compiler.rkt  trusted-q  driver (policy, verified opt, rendering), the Q
#                              analogue of compiler.rkt
#   store-schema.rkt trusted-q journal DDL appended to the rendered pg DDL
#   checks/check-q-single-semantics.sh  untrusted  G2-05's QM-18 gate (no
#                              second Q-IR evaluator under compiler/ or checks/),
#                              classed by G2-06b like the other gate scripts
#                              (check-emitter-purity.rkt, check-kir-lint.rkt): it
#                              is not counted, and its own fail-closed self-test
#                              and the QM-18 mutant (check-q-mutants.sh) check it
#   q-rules.rkt     support-q  sequent policy judgments (cf. protocol-rules); G2-27:
#                              scope -> context key, one database per query
#   checks/q-ni-project.rkt untrusted  G2-27: drives q-compiler over the project-NI
#                              fixture checks/q-ni-project*.json (out; FG-shaped,
#                              synthetic); `query` runs it, and it is QM-17's catcher
#   q-datalog.rkt   support-q  Datalog elaborator; its output is re-checked by
#                              q-rules (G2-DESIGN §7.2 support class)
#   q-coll.rkt      trusted-q  G2-22a: the collation core: key_c / le_c / rtrim_sp as
#                              uninterpreted functions plus their ground axioms (Q-sym),
#                              and the concrete key and pad-compare over the pinned
#                              tables (Q-conc); named PAD / NO PAD collations (C20)
#   checks/coll-axioms.rkt trusted-q  G2-22a: the total check of q-coll's concrete
#                              instance against those axioms over every table entry
#                              (Critic C8; must-fail QM-45, run by `coll-axioms`)
#   compiler/collation/*.tbl untrusted  G2-22a: weight tables extracted from MySQL by
#                              checks/extract-collation.sh (untrusted), pinned by
#                              checks/golden/collation.sha256, re-extracted and
#                              byte-compared, and re-checked by coll-axioms.rkt in the
#                              `coll-axioms` check (checks/check-coll-axioms.sh, untrusted)
#
# G2-05 collapse delta (G2-06b). The report also prints the TCB-Q change made
# by G2-05 (q-interp collapse; eval-q-concrete and eval-pred-concrete deleted),
# and current TCB-Q minus the post-G2-05 figure. The sandbox has no .git, so
# both ends are constants, measured by each commit's own tcb-report.sh on a
# `git archive` copy: 42fbf33 (pre, = f9ee810^) TCB-Q 1383, f9ee810 (G2-05)
# TCB-Q 1314. Per module, code-only: q-core 1166 -> 792, q-interp 0 -> 252,
# q-dom 0 -> 53; q-schema 106, q-compiler 103, store-schema 8 unchanged.
#
# Frozen-lowering gate (G2-33; G2-DESIGN §1.2, §2.2, Critic C13). G2 adds no
# emitter code: K-IR widening is by erasure in the interpreter, so the frozen
# lowering set (lower.rkt, lower-c.rkt, lower-erl.rkt) gets 0 new lines. The
# table `frozen` below pins each file's `wc -l` and sha256. A missing file, a
# changed line count or a changed hash fails the run (exit 1) with a
# "frozen-lowering: FAIL" line naming the file; otherwise the run prints
# "frozen-lowering: PASS". It runs right after the classification gate, before
# the report, so it fails in seconds (kir runs this script first).
# The pins were taken at e0ca115 (g1-integration after G2-04). lower* are
# unchanged through G2-04: they were last edited at da17781 (G1-14), and
# `git diff da17781 e0ca115 -- compiler/lower.rkt compiler/lower-c.rkt
# compiler/lower-erl.rkt` is empty. Changing a pin needs a named plan task:
# the G2 exit row claims "lower* sha256 unchanged since G2-04". The mutant
# patches that edit lower* (checks/mutants/) are applied in scratch copies by
# check-interp-mutants.sh, which does not run this script, so this gate does
# not kill them in place of their own catchers.
set -eu
root=${1:-.}
cd "$root"
test -d compiler || { echo "tcb-report: no compiler/ under $root" >&2; exit 2; }

baseline=178
budget=800
# G2 baseline, measured at 75554b7 with this classification (G2-06a).
base_sha=75554b7
base_tcbk=1236
base_tcbq=1383
# G2-05 collapse ends (G2-06b): pre = 42fbf33, post = f9ee810.
g205_pre_sha=42fbf33
g205_pre_tcbq=1383
g205_sha=f9ee810
g205_tcbq=1314

# class  file  [baseline whole-file lines at 4fa3461, support class only]
#        checked rows: checked file differential mutant
#        spec-source rows: spec-source specs/<name>.g2s.shen (G2S-06a′)
table='
trusted compiler/prims.rkt
trusted compiler/kir-sig.rkt
trusted compiler/kir-interp.rkt
trusted compiler/kir-dom.rkt
trusted compiler/kir-verify.rkt
trusted compiler/residual.rkt
trusted compiler/residual-eval.rkt
trusted compiler/kir-tv.rkt
trusted compiler/lower.rkt
trusted compiler/lower-c.rkt
trusted compiler/abi.rkt
trusted compiler/kir-compile.rkt
trusted compiler/kir-erase-check.rkt
checked compiler/lower-erl.rkt checks/check-ledger.sh checks/mutants/M8.patch
checked lang/g2s-constructs.rktd compiler/lang/g2s-coverage.rkt checks/mutants/CV-1.patch
checked compiler/codec-ref.rkt checks/check-codec.sh checks/mutants/QM-46.patch
checked compiler/lang/dsl-read.rkt compiler/lang/g2s-kx.rkt checks/mutants/RD-1.patch
checked lang/shen/kernel/sir.shen compiler/lang/g2s-kx.rkt checks/mutants/RD-2.patch
checked lang/shen/sir-eval/machine.shen compiler/lang/g2s-kx.rkt checks/mutants/SM-1.patch
checked lang/shen/sir-eval/q.shen compiler/lang/g2s-kx.rkt checks/mutants/SM-3.patch
checked lang/shen/sir-eval/op.shen compiler/lang/g2s-kx.rkt checks/mutants/SM-6.patch
checked lang/shen/sir-eval/inv.shen compiler/lang/g2s-kx.rkt checks/mutants/INV-S1.patch
checked compiler/lang/inv-x1.rkt compiler/lang/g2s-kx.rkt checks/mutants/INV-M6.patch
checked compiler/q-import.rkt checks/check-q-import.sh checks/mutants/QI-1.patch
checked compiler/q-render.rkt checks/check-postgres.sh checks/mutants/QM-10p.patch
checked compiler/legacy.rkt checks/check-postgres.sh checks/mutants/QM-12.patch
checked compiler/legacy-cite.rkt checks/check-postgres.sh checks/mutants/LR-M3.patch
checked compiler/sql-classes.rktd checks/check-postgres.sh checks/mutants/SC-1.patch
checked compiler/coll-pg.rkt checks/check-postgres.sh checks/mutants/CP-1.patch
support compiler/sequent.rkt 59
support compiler/kir-rules.rkt 40
support compiler/protocol-rules.rkt 41
support compiler/diagnostics.rkt 36
support compiler/vc-scope.rkt 6
support compiler/kir-contracts.rkt 0
support compiler/effect-sig.rkt 0
support compiler/lang/op-elab.rkt 0
support compiler/lang/g2s-table.rkt 0
support compiler/lang/g2s-coverage.rkt 0
support compiler/lang/g2s-gen.rkt 0
support compiler/lang/kernel-sound.rkt 0
support compiler/lang/g2s-decl.rkt 0
support compiler/lang/g2s-kx.rkt 0
checked lang/shen/kernel/values.shen compiler/lang/kernel-sound.rkt checks/mutants/KS-1.patch
checked lang/shen/kernel/terms.shen compiler/lang/g2s-kx.rkt checks/mutants/KX-1.patch
checked lang/shen/kernel/int64.shen compiler/lang/g2s-kx.rkt checks/mutants/SM-0.patch
checked lang/shen/kernel/text.shen compiler/lang/g2s-kx.rkt checks/mutants/TXT-1.patch
checked lang/shen/kernel/printer.shen compiler/lang/g2s-kx.rkt checks/mutants/PR-1.patch
checked lang/shen/kernel/forms.shen compiler/lang/g2s-kx.rkt checks/mutants/DF-1.patch
out lang/shen/kx/prelude.kx.shen
spec-source specs/c7-shaped.g2s.shen
spec-source specs/ledger.g2s.shen
spec-source specs/typed-rp.g2s.shen
out lang/shen/kx/doc/c5-list.g2s.shen
out lang/shen/kx/doc/controls.rktd
out lang/shen/kx/gread/edge.g2s.shen
out lang/shen/kx/gread/ledger-core.g2s.shen
out lang/shen/kx/l2/skips.rktd
out lang/shen/kx/l3/skips.rktd
out lang/shen/kx/inv/expected.rktd
out lang/shen/kx/inv/c7-facts.rktd
out lang/shen/kx/c7-k12.kx.shen
out lang/shen/kx/c5-list.kx.shen
out lang/shen/kx/c5-probe.kx.shen
out lang/shen/kx/labels.rktd
out lang/shen/kx/kir/twins.rktd
out lang/shen/kx/q/twins.rktd
out lang/shen/kx/eff/twins.rktd
out lang/shen/kx/op/twins.rktd
out lang/shen/kx/cases/bad-coll-fail.kx.shen
out lang/shen/kx/cases/call-argtype-fail.kx.shen
out lang/shen/kx/cases/call-arity-fail.kx.shen
out lang/shen/kx/cases/call-nary-pass.kx.shen
out lang/shen/kx/cases/call-result-fail.kx.shen
out lang/shen/kx/cases/defn-fits-pass.kx.shen
out lang/shen/kx/cases/defn-plus-fail.kx.shen
out lang/shen/kx/known/defn-unknown.kx.shen
out lang/shen/kx/cases/dml-out-fail.kx.shen
out lang/shen/kx/cases/em-lp1-fail.kx.shen
out lang/shen/kx/cases/em01-fail.kx.shen
out lang/shen/kx/cases/em01-pass.kx.shen
out lang/shen/kx/cases/em05-fail.kx.shen
out lang/shen/kx/cases/em05-pass.kx.shen
out lang/shen/kx/cases/em07-fail.kx.shen
out lang/shen/kx/cases/em10-fail.kx.shen
out lang/shen/kx/cases/em10-pass.kx.shen
out lang/shen/kx/cases/g1-fail.kx.shen
out lang/shen/kx/cases/kx1-fail.kx.shen
out lang/shen/kx/cases/kx1-pass.kx.shen
out lang/shen/kx/cases/kx2-antijoin-pass.kx.shen
out lang/shen/kx/cases/onalias-fail.kx.shen
out lang/shen/kx/cases/onalias-pass.kx.shen
out lang/shen/kx/cases/onalias-wvar-fail.kx.shen
out lang/shen/kx/cases/lock-out-fail.kx.shen
out lang/shen/kx/cases/lock-tx-pass.kx.shen
out lang/shen/kx/cases/op-create-pass.kx.shen
out lang/shen/kx/cases/optnl-cmp-fail.kx.shen
out lang/shen/kx/cases/optnl-cmp-pass.kx.shen
out lang/shen/kx/cases/optnl-insert-fail.kx.shen
out lang/shen/kx/cases/optnl-insert-pass.kx.shen
out lang/shen/kx/cases/optnl-res-pass.kx.shen
out lang/shen/kx/cases/qm00-fail.kx.shen
out lang/shen/kx/cases/qm00-pass.kx.shen
out lang/shen/kx/cases/qm01-fail.kx.shen
out lang/shen/kx/cases/qm01-pass.kx.shen
out lang/shen/kx/cases/qm02-fail.kx.shen
out lang/shen/kx/cases/qm02-pass.kx.shen
out lang/shen/kx/cases/qm11-fail.kx.shen
out lang/shen/kx/cases/qm11-pass.kx.shen
out lang/shen/kx/cases/qm28-fail.kx.shen
out lang/shen/kx/cases/qm29-fail.kx.shen
out lang/shen/kx/cases/qm29-pass.kx.shen
out lang/shen/kx/cases/qm32-fail.kx.shen
out lang/shen/kx/cases/qm36-fail.kx.shen
out lang/shen/kx/cases/qm36-pass.kx.shen
out lang/shen/kx/cases/qm40-fail.kx.shen
out lang/shen/kx/cases/qm40-pass.kx.shen
out lang/shen/kx/cases/sw-catch-pass.kx.shen
out lang/shen/kx/cases/sw2-fail.kx.shen
out lang/shen/kx/cases/em03-fail.kx.shen
out lang/shen/kx/cases/em03-pass.kx.shen
out lang/shen/kx/cases/em07-pass.kx.shen
out lang/shen/kx/cases/em08-fail.kx.shen
out lang/shen/kx/cases/em08-pass.kx.shen
out lang/shen/kx/cases/em09-fail.kx.shen
out lang/shen/kx/cases/em09-pass.kx.shen
out lang/shen/kx/cases/qm32-pass.kx.shen
out lang/shen/kx/cases/dml-out-pass.kx.shen
out lang/shen/kx/cases/lock-in-pass.kx.shen
out lang/shen/kx/cases/bad-coll-pass.kx.shen
out lang/shen/kx/cases/defn-plus-pass.kx.shen
out lang/shen/kx/cases/call-arity-pass.kx.shen
out lang/shen/kx/cases/call-argtype-pass.kx.shen
out lang/shen/kx/cases/g1-pass.kx.shen
out lang/shen/kx/cases/em-lp1-pass.kx.shen
out lang/shen/kx/cases/del-fail.kx.shen
out lang/shen/kx/cases/del-pass.kx.shen
out lang/shen/kx/cases/ord-fail.kx.shen
out lang/shen/kx/cases/ord-pass.kx.shen
out lang/shen/kx/cases/page-c5-pass.kx.shen
out lang/shen/kx/cases/page-cursor-fail.kx.shen
out lang/shen/kx/cases/page-header-fail.kx.shen
out lang/shen/kx/cases/page-key-fail.kx.shen
out lang/shen/kx/cases/page-limit-fail.kx.shen
out lang/shen/kx/cases/page-link-fail.kx.shen
out lang/shen/kx/cases/page-map-fail.kx.shen
out lang/shen/kx/cases/page-noclause-fail.kx.shen
out lang/shen/kx/cases/page-noorder-fail.kx.shen
out lang/shen/kx/cases/page-nulls-fail.kx.shen
out lang/shen/kx/cases/page-pass.kx.shen
out lang/shen/kx/cases/page-readpage-fail.kx.shen
out lang/shen/kx/cases/page-rowopt-fail.kx.shen
out lang/shen/kx/cases/sdel-fail.kx.shen
out lang/shen/kx/cases/sdel-pass.kx.shen
out lang/shen/kx/cases/upd-arm-fail.kx.shen
out lang/shen/kx/cases/upd-arm-pass.kx.shen
out lang/shen/kx/cases/upd-col-fail.kx.shen
out lang/shen/kx/cases/upd-out-fail.kx.shen
out lang/shen/kx/cases/upd-pass.kx.shen
out lang/shen/kx/cases/upd-res-fail.kx.shen
out lang/shen/kx/cases/upd-shadow-fail.kx.shen
out lang/shen/kx/cases/upd-shadow-ambig-fail.kx.shen
out lang/shen/kx/cases/upd-swallow-pass.kx.shen
out lang/shen/kx/cases/upd-type-fail.kx.shen
out lang/shen/kx/cases/upd-where-fail.kx.shen
out lang/shen/kx/cases/upd-vshadow-fail.kx.shen
out lang/shen/kx/cases/upd-vshadow-ambig-fail.kx.shen
out lang/shen/kx/cases/upd-lshadow-fail.kx.shen
out lang/shen/kx/cases/upd-lshadow-ambig-fail.kx.shen
out lang/shen/kx/cases/upd-opt-fail.kx.shen
out lang/shen/kx/cases/del-touch-fail.kx.shen
out lang/shen/kx/cases/upd-shadow-col-pass.kx.shen
out lang/shen/kx/cases/upd-shadow-arg-pass.kx.shen
out lang/shen/kx/cases/upd-colref-fail.kx.shen
out lang/shen/kx/cases/upd-vshadow-col-pass.kx.shen
out lang/shen/kx/cases/upd-vshadow-arg-pass.kx.shen
out lang/shen/kx/cases/upd-lshadow-col-pass.kx.shen
out lang/shen/kx/cases/upd-lshadow-arg-pass.kx.shen
out lang/shen/kx/cases/upd-where-ambig-fail.kx.shen
out lang/shen/kx/cases/upd-where-ambig1-fail.kx.shen
out lang/shen/kx/cases/upd-where-ambig-pass.kx.shen
out lang/shen/kx/cases/page-rowtable-fail.kx.shen
out lang/shen/kx/cases/page-respond-fail.kx.shen
out lang/shen/kx/cases/upd-errshadow-fail.kx.shen
out lang/shen/kx/cases/upd-errshadow-ins-fail.kx.shen
out lang/shen/kx/cases/upd-errshadow-col-pass.kx.shen
out lang/shen/kx/cases/upd-errshadow-ins-col-pass.kx.shen
out lang/shen/kx/cases/page-maphyg-fail.kx.shen
out lang/shen/kx/cases/page-maphyg-pass.kx.shen
out lang/shen/kx/cases/page-maphyg-res-fail.kx.shen
out lang/shen/kx/cases/page-maphyg-res-pass.kx.shen
support compiler/lang/g2s-lint.rkt 0
untrusted compiler/kir-pe.rkt
untrusted compiler/cegis.rkt
untrusted compiler/spec-compat.rkt
untrusted compiler/compiler.rkt
untrusted compiler/obligations-report.rkt
untrusted compiler/harness-gen.rkt
untrusted compiler/lang/shen-bridge.rkt
untrusted compiler/lang/l0-kstep.rkt
untrusted compiler/lang/l1-kstep.rkt
untrusted compiler/lang/l2-diff.rkt
untrusted compiler/lang/l3-loop.rkt
untrusted checks/check-kir-lint.rkt
untrusted checks/check-emitter-purity.rkt
untrusted checks/check-q-single-semantics.sh
untrusted checks/purity-reserved-vocab.txt
out checks/purity-fixture-state.json
untrusted checks/mutant-build.rkt
untrusted checks/codec-diff.rkt
untrusted nix/shen-jit.nix
untrusted nix/thorn-run.sh
untrusted checks/check-g2s-toolchain.sh
untrusted checks/check-g2s-thorn.sh
untrusted checks/q-import-diff.rkt
untrusted checks/pg-typed-diff.rkt
untrusted checks/legacy-audit.rkt
out checks/legacy/contract.json
out checks/legacy/seed.tsv
untrusted checks/legacy-cite-diff.rkt
out checks/legacy/classify.json
out checks/legacy/obligations.json
untrusted checks/qstrict.rkt
out checks/qstrict/schema.json
out checks/qstrict/corpus.json
out checks/qlock/corpus.json
untrusted checks/pg-coll-diff.rkt
untrusted checks/check-pg-coll.sh
untrusted checks/qpage.rkt
untrusted checks/check-pg-page.sh
out checks/qtx/schema.json
out checks/qtx/corpus.json
untrusted checks/check-pg-agg.sh
untrusted checks/q-ni-project.rkt
out checks/q-ni-project.schema.json
out checks/q-ni-project.queries.json
out checks/q-ni-project-leaks.queries.json
trusted-q compiler/q-core.rkt
trusted-q compiler/q-interp.rkt
trusted-q compiler/q-dom.rkt
trusted-q compiler/q-schema.rkt
trusted-q compiler/q-compiler.rkt
trusted-q compiler/store-schema.rkt
trusted-q compiler/q-coll.rkt
trusted-q checks/coll-axioms.rkt
untrusted compiler/collation/utf8mb3_general_ci.tbl
untrusted compiler/collation/utf8mb3_bin.tbl
untrusted compiler/collation/utf8mb4_bin.tbl
untrusted compiler/collation/latin1_swedish_ci.tbl
untrusted compiler/collation/utf8mb4_unicode_ci.tbl
untrusted compiler/collation/utf8mb4_0900_ai_ci.tbl
untrusted checks/extract-collation.sh
untrusted checks/check-coll-axioms.sh
support-q compiler/q-rules.rkt
support-q compiler/q-datalog.rkt
out checks/qnull/schema.json
out checks/qnull/queries.json
out checks/qnull/corpus.json
out checks/qcoll/schema.json
out checks/qcoll/queries.json
out checks/qcoll/corpus.json
out checks/qpage/schema.json
out checks/qpage/queries.json
out checks/qpage/corpus.json
out checks/qpage/pg-schema.json
out checks/qpage/pg-queries.json
out checks/qpage/pg-corpus.json
out checks/qpage/explain.json
out checks/qagg/schema.json
out checks/qagg/queries.json
out checks/qagg/corpus.json
out compiler/rollout-compiler.rkt
out compiler/layout.rkt
out compiler/test-fixtures/legacy-signature.rkt
out compiler/test-fixtures/kir-verify-test.rkt
out compiler/test-fixtures/pe-differential.rkt
out compiler/test-fixtures/tv-test.rkt
out compiler/test-fixtures/erl-lower-test.rkt
out compiler/test-fixtures/pe-c-test.rkt
out compiler/test-fixtures/residual-reader.rkt
out compiler/test-fixtures/effect-sig-test.rkt
out compiler/test-fixtures/ports-sample.g2s.shen
out compiler/test-fixtures/ports-sample.json
untrusted checks/check-em-mutants.sh
'

rows=$(printf '%s\n' "$table" | awk 'NF')
fail=0

# Table rows must name existing files, each once.
dups=$(printf '%s\n' "$rows" | awk '{print $2}' | LC_ALL=C sort | uniq -d)
for f in $dups; do echo "DUPLICATE classification: $f" >&2; fail=1; done
for f in $(printf '%s\n' "$rows" | awk '{print $2}'); do
  test -f "$f" || { echo "MISSING classified module: $f" >&2; fail=1; }
done
# Every compiler module must be classified.
for f in $(find compiler -type f -name '*.rkt' | LC_ALL=C sort); do
  printf '%s\n' "$rows" | awk -v f="$f" '$2 == f {found=1} END {exit !found}' ||
    { echo "UNCLASSIFIED module: $f (classify it in checks/tcb-report.sh)" >&2; fail=1; }
done
# G2S-06a′: every .shen/.rktd file anywhere under ROOT must be classified too.
for f in $(find . -name .git -prune -o -type f \( -name '*.shen' -o -name '*.rktd' \) -print |
           sed 's|^\./||' | LC_ALL=C sort); do
  printf '%s\n' "$rows" | awk -v f="$f" '$2 == f {found=1} END {exit !found}' ||
    { echo "UNCLASSIFIED file: $f (classify every .shen/.rktd in checks/tcb-report.sh)" >&2; fail=1; }
done
# Every row has a known class; every checked row names an existing
# differential and an existing mutant.
bad=$(printf '%s\n' "$rows" | awk '$1 !~ /^(trusted|support|trusted-q|support-q|checked|untrusted|spec-source|out)$/ {print $1 ":" $2}')
for r in $bad; do echo "UNKNOWN class in row: $r" >&2; fail=1; done
# A spec-source row names a DSL spec module, specs/<name>.g2s.shen, and nothing else.
badsrc=$(printf '%s\n' "$rows" | awk '$1 == "spec-source" && ($2 !~ /^specs\/[^\/]+\.g2s\.shen$/ || NF != 2) {print $2}')
for f in $badsrc; do echo "SPEC-SOURCE row is not a single specs/*.g2s.shen path: $f" >&2; fail=1; done
for f in $(printf '%s\n' "$rows" | awk '$1 == "checked" {print $2}'); do
  set -- $(printf '%s\n' "$rows" | awk -v f="$f" '$1 == "checked" && $2 == f {print $3, $4, $5}')
  if [ "$#" -lt 1 ] || [ -z "${1:-}" ]; then
    echo "CHECKED module $f names no differential" >&2; fail=1
  elif [ ! -f "$1" ]; then
    echo "CHECKED module $f: differential $1 does not exist" >&2; fail=1
  fi
  if [ "$#" -lt 2 ] || [ -z "${2:-}" ]; then
    echo "CHECKED module $f names no mutant" >&2; fail=1
  elif [ ! -f "$2" ]; then
    echo "CHECKED module $f: mutant $2 does not exist" >&2; fail=1
  fi
  if [ "$#" -gt 2 ]; then
    echo "CHECKED module $f: extra fields after the mutant" >&2; fail=1
  fi
done
test "$fail" -eq 0 || { echo "FAIL tcb-report: classification incomplete" >&2; exit 1; }

# Frozen-lowering gate (G2-33): file, wc -l, sha256, pinned at e0ca115.
frozen='
compiler/lower.rkt 90 9c5e327f08c18049f88a3210b2ad3648869b0b690ed73318241ab4b99c40fe6e
compiler/lower-c.rkt 205 33df8afd3eb8d25a916b5265e44a2d975a3b9963e90c87608d7e6ec70a644872
compiler/lower-erl.rkt 461 0884dcb07f98008336854d5b6107988991e0685abcb1285b72d0200bf4edf267
'
sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}
ffail=0
nfrozen=0
while read -r f want_n want_h; do
  test -n "$f" || continue
  nfrozen=$((nfrozen + 1))
  if [ ! -f "$f" ]; then
    echo "frozen-lowering: FAIL $f missing" >&2; ffail=1; continue
  fi
  n=$(wc -l < "$f" | tr -d ' ')
  h=$(sha256_of "$f")
  if [ "$n" != "$want_n" ]; then
    echo "frozen-lowering: FAIL $f lines $want_n -> $n" >&2; ffail=1
  fi
  if [ "$h" != "$want_h" ]; then
    echo "frozen-lowering: FAIL $f sha256 $want_h -> $h" >&2; ffail=1
  fi
done <<EOF
$frozen
EOF
test "$nfrozen" -eq 3 ||
  { echo "frozen-lowering: FAIL expected 3 pinned files, read $nfrozen" >&2; ffail=1; }
test "$ffail" -eq 0 ||
  { echo "FAIL tcb-report: frozen lowering set changed (G2-33; 0 new lines in lower* during G2)" >&2; exit 1; }
echo "frozen-lowering: PASS (lower.rkt, lower-c.rkt, lower-erl.rkt match the e0ca115 pins)"
echo

# Lines outside top-level (module+ test ...) forms: "total code".
nontest() {
  awk '
    /^\(/ { intest = ($0 ~ /^\(module\+ test([ \t]|$)/) }
    !intest { n++; if ($0 !~ /^[ \t]*$/ && $0 !~ /^[ \t]*;/) c++ }
    END { printf "%d %d\n", n, c }' "$1"
}

# The sequent.rkt discharge/expect region, measured the same way as the baseline.
seq_region=$(awk '
  /^\(struct term / { on = 1 }
  on && /^\(define \(expect / { inexpect = 1 }
  on && inexpect && /^[ \t]*$/ { exit }
  on { n++ }
  END { print n + 0 }' compiler/sequent.rkt)
test "$seq_region" -gt 0 ||
  { echo "tcb-report: discharge/expect region not found in compiler/sequent.rkt" >&2; exit 2; }

code_of() {
  t=0
  for f in $(printf '%s\n' "$rows" | awk -v c="$1" '$1 == c {print $2}'); do
    set -- $(nontest "$f")
    t=$((t + $2))
  done
  echo "$t"
}
tcbk=$(( $(code_of trusted) + seq_region ))
tcbq=$(code_of trusted-q)
supk=$(code_of support)
supq=$(code_of support-q)
chk=$(code_of checked)
base_comb=$((base_tcbk + base_tcbq))
comb=$((tcbk + tcbq))
sgn() { if [ "$1" -ge 0 ]; then echo "+$1"; else echo "$1"; fi; }

echo "G2 TCB headline (G2-06a). Code-only: non-blank, non-comment, outside (module+ test)."
printf '%-36s %8s %8s %8s\n' metric "base@${base_sha}" now delta
printf '%-36s %8s %8s %8s\n' "TCB-K (trusted + sequent region)" "$base_tcbk" "$tcbk" "$(sgn $((tcbk - base_tcbk)))"
printf '%-36s %8s %8s %8s\n' "TCB-Q (trusted-q)" "$base_tcbq" "$tcbq" "$(sgn $((tcbq - base_tcbq)))"
printf '%-36s %8s %8s %8s\n' "combined TCB-K + TCB-Q" "$base_comb" "$comb" "$(sgn $((comb - base_comb)))"
echo "TCB-Q delta from G2-05 (q-interp collapse, ${g205_pre_sha} -> ${g205_sha}): ${g205_pre_tcbq} -> ${g205_tcbq} ($(sgn $((g205_tcbq - g205_pre_tcbq))))"
echo "TCB-Q since G2-05 (${g205_sha}): ${g205_tcbq} -> ${tcbq} ($(sgn $((tcbq - g205_tcbq))))"
echo "support class, code-only (reported, not counted): K ${supk}, Q ${supq}"
echo "checked class, code-only (not counted): ${chk}"
nsrc=$(printf '%s\n' "$rows" | awk '$1 == "spec-source" {n++} END {print n + 0}')
echo "spec-source class (G2S-06a′; evidence input, not code, not counted): ${nsrc} file(s)"
echo "checked list (module, differential, mutant):"
if printf '%s\n' "$rows" | awk '$1 == "checked" {found=1} END {exit !found}'; then
  printf '%s\n' "$rows" | awk '$1 == "checked" {printf "  %s  differential=%s  mutant=%s\n", $2, $3, $4}'
else
  echo "  (none)"
fi
echo "No budget is enforced here: the TCB budget is gate R-TCB."
echo

echo "K-IR TCB report (G1-15). Baseline ${baseline} lines at 4fa3461."
echo
for class in trusted support untrusted out; do
  echo "== $class"
  printf '%-44s %6s %8s %6s\n' module wc-l non-test code
  printf '%s\n' "$rows" | awk -v c="$class" '$1 == c {print $2}' |
    while read -r f; do
      raw=$(wc -l < "$f" | tr -d ' ')
      set -- $(nontest "$f")
      printf '%-44s %6s %8s %6s\n' "$f" "$raw" "$1" "$2"
    done
  printf '%s\n' "$rows" | awk -v c="$class" '$1 == c {print $2}' | {
    traw=0; tnt=0; tc=0
    while read -r f; do
      raw=$(wc -l < "$f" | tr -d ' ')
      set -- $(nontest "$f")
      traw=$((traw + raw)); tnt=$((tnt + $1)); tc=$((tc + $2))
    done
    printf '%-44s %6s %8s %6s\n' "total $class" "$traw" "$tnt" "$tc"
  }
  echo
done

trusted_nt=0; trusted_code=0
for f in $(printf '%s\n' "$rows" | awk '$1 == "trusted" {print $2}'); do
  set -- $(nontest "$f")
  trusted_nt=$((trusted_nt + $1)); trusted_code=$((trusted_code + $2))
done
after=$((trusted_nt + seq_region))
support_base=$(printf '%s\n' "$rows" | awk '$1 == "support" {s += $3} END {print s + 0}')
support_now=0
for f in $(printf '%s\n' "$rows" | awk '$1 == "support" {print $2}'); do
  support_now=$((support_now + $(wc -l < "$f" | tr -d ' ')))
done

echo "== like-for-like compare (sequent.rkt discharge/expect counted on both sides)"
echo "baseline (4fa3461 function ranges incl. sequent 5-24)      ${baseline}"
echo "sequent.rkt discharge/expect region now                     ${seq_region}"
echo "trusted modules, non-test lines                            ${trusted_nt}"
echo "after = trusted non-test + sequent region                  ${after}"
echo "after, non-blank non-comment trusted + sequent region      $((trusted_code + seq_region))"
echo "ratio after/baseline (x100)                                $((after * 100 / baseline))"
echo "excluding sequent on both sides: $((baseline - seq_region)) -> ${trusted_nt}"
echo "support class whole-file lines: ${support_base} at 4fa3461 -> ${support_now} now (outside the ${baseline} on both sides)"
if [ "$after" -gt "$budget" ]; then
  echo "FLAG: like-for-like trusted lines ${after} > ${budget} (G1-DESIGN §12 review threshold; Reuben §7.4 accepted ~640-660)"
fi
echo
echo "Q-IR TCB report (G2-06a). First counted at ${base_sha}."
echo
for class in trusted-q support-q checked; do
  echo "== $class"
  printf '%-44s %6s %8s %6s\n' module wc-l non-test code
  printf '%s\n' "$rows" | awk -v c="$class" '$1 == c {print $2}' | {
    traw=0; tnt=0; tc=0
    while read -r f; do
      raw=$(wc -l < "$f" | tr -d ' ')
      set -- $(nontest "$f")
      printf '%-44s %6s %8s %6s\n' "$f" "$raw" "$1" "$2"
      traw=$((traw + raw)); tnt=$((tnt + $1)); tc=$((tc + $2))
    done
    printf '%-44s %6s %8s %6s\n' "total $class" "$traw" "$tnt" "$tc"
  }
  echo
done
echo "PASS tcb-report: every compiler module is classified"
echo "PASS tcb-report: every .shen/.rktd file in the tree is classified (G2S-06a′)"
