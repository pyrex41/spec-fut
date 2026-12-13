;; SQL error classes (G2-23′; G2-DAG-PG row G2-23′, errata E-1, E-4, E-6, E-11; G2-DESIGN §3.6).
;; One row per class: (class kind (MySQL codes) ((PG SQLSTATE constraint-suffix) ...)).
;;   kind   stmt  a statement outcome: the statement is rolled back and nothing it wrote stays;
;;                q-interp's DML (q-dml) yields these, set-valued (SqlErr S);
;;          env   an environment outcome (input word of the op machine, never from data).
;;   MySQL codes are documentary (the legacy engine, fg-f4's traces); only the PG side is checked.
;;   A PG error (SQLSTATE, constraint name) belongs to the class whose entry has that SQLSTATE and
;;   either no suffix (#f) or a suffix the constraint name ends with; exactly one class may match.
;; tcb-report class: checked. differential checks/check-postgres.sh (the strict corpus
;; checks/qstrict: PG's class in classes(S), and equal post-state; the env rows are checked against
;; PG's own condition names); mutant checks/mutants/SC-1.patch (dup-key given 23P01).
;; q-render.rkt reads it: the SQLSTATEs of the stmt rows are the ones a statement's savepoint
;; catches (ROLLBACK TO); any other error rolls back the transaction.
((too-long          stmt (1406)      (("22001" #f)))
 (not-null          stmt (1048 1364) (("23502" #f)))
 (out-of-range      stmt (1264)      (("22003" #f) ("23514" "__range")))
 (bad-date          stmt (1292)      (("22007" #f) ("22008" #f) ("23514" "__date")))
 (dup-key           stmt (1062)      (("23505" #f)))
 (fk-missing        stmt (1452)      (("23503" #f)))
 (bad-string        stmt (1366)      (("23514" "__bmp")))
 (bad-param         stmt (1525)      (("22P02" #f)))
 (deadlock          env  (1213)      (("40P01" #f)))
 (lock-wait-timeout env  (1205)      (("55P03" #f)))
 (statement-timeout env  (3024)      (("57014" #f))))
