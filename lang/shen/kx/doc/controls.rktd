;; G2S-11 must-fail controls on the language examples. tcb-report class: out (test fixtures).
;; compiler/lang/g2s-kx.rkt --suite doc derives each fixture from MODULE by one textual substitution
;; (the needle must occur exactly once), types it with the pinned Shen, and requires REJECT by the
;; named definition (an ERROR, an UNKNOWN or a rejection elsewhere is red). The unchanged module must
;; lint clean and type PASS in the same run, so each fixture differs from a PASS module in one place.
;; LINT lists the example modules that must lint clean (c5-list's Shen leg is not available at M1a).
((module "specs/c7-shaped.g2s.shen")
 (lint "specs/c7-shaped.g2s.shen" "lang/shen/kx/doc/c5-list.g2s.shen")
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
        g2s.op.c7-create-issue)))
