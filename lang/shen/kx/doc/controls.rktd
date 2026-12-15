;; G2S-11 must-fail controls on the language examples. tcb-report class: out (test fixtures).
;; compiler/lang/g2s-kx.rkt --suite doc derives each fixture from MODULE by one textual substitution
;; (the needle must occur exactly once), types it with the pinned Shen, and requires REJECT by the
;; named definition (an ERROR, an UNKNOWN or a rejection elsewhere is red). The unchanged module must
;; lint clean and type PASS in the same run, so each fixture differs from a PASS module in one place.
;; The run prints each control's Shen error tail. The pinned Shen names only the rejecting definition
;; ("type error in rule 1 of D"), not the rule that failed, so a control naming the whole-op definition
;; shows that the op is ill-typed, and the single substitution against a PASS module is what ties the
;; rejection to its target.
;; LINT lists the example modules that must lint clean; TYPECHECK the example modules (besides MODULE)
;; that must also type PASS within 3M inferences (c5-list, with the G2S-03c page schemas).
((module "specs/c7-shaped.g2s.shen")
 (lint "specs/c7-shaped.g2s.shen" "lang/shen/kx/doc/c5-list.g2s.shen")
 (typecheck "lang/shen/kx/doc/c5-list.g2s.shen")
 (controls
  ;; NL-1 (G2S-11 row; L4.2, the control moved from G2-L0): a nullable column left unrefined
  (NL-1 "(lessons_learned (option lessons-label)) (created_by_user_id (option user-id))"
        "(lessons_learned (option lessons-label))"
        g2s.nullable-unrefined.issue.created_by_user_id)
  ;; Doc-1: kernel eq on an option instead of some-is
  (Doc-1 "(unless (some-is got 1) (fail lock-busy))"
         "(unless (eq got (some 1)) (fail lock-busy))"
         g2s.op.c7-create-issue)
  ;; Doc-2: the seq argument of issue-name typed seq-num (pre-Rev1); next-seq yields an i64
  (Doc-2 "(formatter issue-name ((code issue-code) (seq i64))"
         "(formatter issue-name ((code issue-code) (seq seq-num))"
         g2s.op.c7-create-issue)
  ;; Doc-3: the in-tx kick written (phase post-commit) (A4, EM-01/07)
  (Doc-3 "ins.last-id\n            (emit issue-events created (record (issue-id ins.last-id)) (phase legacy-in-tx))"
         "ins.last-id\n            (emit issue-events created (record (issue-id ins.last-id)) (phase post-commit))"
         g2s.op.c7-create-issue)
  ;; Doc-4: n5 compares an option against the nullable column name
  (Doc-4 "(true? (= r.name (issue-name code.code seq)))"
         "(true? (= r.name (some (issue-name code.code seq))))"
         g2s.inv.n5-stuck-400)
  ;; SW-2 (E5): a name bound inside a swallow read after it without a (default ...)
  (SW-2 "(default sa none) (default sp none)"
        "(default sa none)"
        g2s.op.c7-create-issue)
  ;; G5-AMB (DECIDE ruling 2026-12-10b): the orphan UPDATE's where with the op input written bare;
  ;; `project_id` is also a webhook_subscriptions column, so g2s.dml.ambiguous-name (projects:295's shape)
  (G5-AMB "(where (= (col orphan_of) (arg project_id)))"
          "(where (= (col orphan_of) project_id))"
          g2s.op.c7-create-issue)
  ;; G5-COL (DECIDE ruling 2026-12-10, must-fail 1): the orphan UPDATE assigns a column the table lacks
  (G5-COL "(paused_reason (some \"Owning OAuth"
          "(pause_reason (some \"Owning OAuth"
          g2s.op.c7-create-issue)
  ;; L42-1 (G2-19; DECIDE orchestrator note 2026-12-10d, must-fail 1): the option refine of the
  ;; nullable project.cx_company_id replaced by a legacy predicate that mentions the column but states
  ;; no NULL handling for it; under the retired M1a approximation (G2S-LANGUAGE D8) it was exempt
  (L42-1 "(refine (show_issue_lessons_learned bool01) (cx_company_id (option company-id))))"
         "(refine (show_issue_lessons_learned bool01)))\n(legacy lr-cx project (in cx_company_id (lits 1 2)) refuse (why \"synthetic\"))"
         g2s.nullable-unrefined.project.cx_company_id)
  ;; L42-2 (G2-19; DECIDE orchestrator note 2026-12-10d, must-fail 2): an (option T') refine whose T'
  ;; (text255) is not the column type (company-id) or a narrowing of it
  (L42-2 "(cx_company_id (option company-id))"
         "(cx_company_id (option text255))"
         g2s.refine-widens.project.cx_company_id)
  ;; EM-LP2 (G2S-07 row): (legacy-phase in-tx) deleted from issue-events, so the as-is in-tx kick
  ;; (phase legacy-in-tx) no longer types (EM-LP1, Shen side); op-elab's unit EM-LP2 is the Racket side
  (EM-LP2 "(phase post-commit) (legacy-phase in-tx)"
          "(phase post-commit)"
          g2s.op.c7-create-issue)))
