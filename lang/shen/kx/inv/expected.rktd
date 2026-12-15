;; G2S-08′ (G2S-DAG row G2S-08, G2-DAG-PG row G2S-08′): the X1 verdict table of specs/c7-shaped.g2s.shen,
;; checked by compiler/lang/g2s-kx.rkt --suite inv against `racket compiler/lang/inv-x1.rkt run`
;; (-M 3, tenants tenant-clean and tenant-dirty, the generated PG constraints of the legacy rows).
;; One row per obligation entry: (ID VARIANT KIND TENANT LEVEL CITED). The row's acceptance:
;; n1 n2 n4 n5 n6 n8 PASS-bounded; n3 EXPECTED-FAIL with all three witnesses on a tenant with a
;; zero-violation lr-11 audit (tenant-clean) or with lr-11 schema-enforced (kind target), UNKNOWN on
;; one with a violator (tenant-dirty) or no audit; n7 UNKNOWN (G2E). n9 n10 n11 (added by G2S-11, not
;; in the row) need environment outcomes, which X1 and L3 do not model: UNKNOWN.
(("n1-fresh-visible" "as-is" "as-is" "-" "PASS-bounded" "")
 ("n2-collisions-only-with-hidden-rows" "as-is" "as-is" "-" "PASS-bounded" "")
 ("n3-proj-seq-unique-naive" "as-is" "as-is" "tenant-clean" "EXPECTED-FAIL" "LR-11")
 ("n3-proj-seq-unique-naive" "as-is" "as-is" "tenant-dirty" "UNKNOWN" "LR-11")
 ("n3-proj-seq-unique-naive" "as-is" "as-is" "-" "UNKNOWN" "LR-11")
 ("n3-proj-seq-unique-naive" "as-is" "target" "-" "EXPECTED-FAIL" "LR-11")
 ("n4-name-unique-when-indexed" "as-is" "as-is" "-" "PASS-bounded" "")
 ("n5-stuck-400" "as-is" "as-is" "-" "PASS-bounded" "")
 ("n6-target-unique" "dev-4228-fix" "as-is" "-" "PASS-bounded" "")
 ("n7-no-race" "-" "as-is" "-" "UNKNOWN" "")
 ("n8-error-leaves-issue-unchanged" "as-is" "as-is" "-" "PASS-bounded" "")
 ("n9-error-leaves-events-unchanged" "as-is" "as-is" "-" "UNKNOWN" "")
 ("n10-lost-tx-500" "as-is" "as-is" "-" "UNKNOWN" "")
 ("n11-no-kick-on-error" "dev-wh-deadlock" "as-is" "-" "UNKNOWN" ""))
