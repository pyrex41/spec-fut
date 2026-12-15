\\ typed-rp.g2s.shen -- the L1 fixture typed-rp as a K10 machine (G2S-05b step A; RATIFY.md
\\ "Orchestrator ruling: G2S-05's L1 leg (2026-12-15)"). tcb-report class: spec-source (hash-pinned
\\ evidence input, not code). It is G2-15's shape_typed restricted to its rows reset and peek
\\ (checks/mutant-build.rkt shape-spec typed-rp, the JSON spelling of the same machine). The inputs
\\ qty, who and at and their types QtyPatch, Name and When are dropped with put and hold.
\\ compiler/lang/g2s-kx.rkt --suite l1 checks that dsl-read's typed core of this file and the JSON
\\ spelling have identical sig, rows and checked clauses, then runs L1: sir-eval
\\ (lang/shen/sir-eval/machine.shen) on typed frames against k-step D-conc on the erased frames,
\\ decoded with the elaborator's dec.
\\ Spelling: type names are lower case (an upper-case Shen symbol is a variable); idx carries the
\\ inline type int 64 signed 0..1 (in the JSON spelling too); effect tokens are written as the K-IR
\\ token strings (in_tx).

(spec-module typed-rp (language g2s 1))

(type qty (int 32 signed (min 0) (max 1000)))
(type mode (enum (storage string) (idle "I") (busy "B") (done "D")))
(type slot (record (mode mode always) (qty qty always) (hold (option qty) nullable)))
(type inner (record (x qty always) (m mode always)))
(type day (date))
(type stamp (timestamp (fsp 0)))
(type ops (enum-open reset peek))

(port jobs (kind enqueue) (sync async) (delivery at-least-once)
  (op put (in inner) (out qty) (max-per-step 2)) (phase in-tx)
  (failure swallow) (dry-run execute) (scope-key tenant)
  (model delayed-fifo) (verify forall-valuations))

(machine typed-rp
  (state (slots (array slot 2) (diag sl))
         (seen (array (option day) 2) (diag sn))
         (extra (array (option inner) 2) (diag ex))
         (last (array stamp 1) (diag ls)))
  (selector op ops)
  (input (idx (int 64 signed (min 0) (max 1))) (day day) (now stamp))
  (reject -1)
  (outputs (got (option qty)) (cnt qty))
  (reject-values (cnt 3))
  (ports jobs)
  (contracts (keep 0))
  (transition reset
    (guard (case (field (get slots idx) mode) (done true) (else false)))
    (update (slots (put slots idx (record (mode (enum mode idle)) (qty 0) (hold none))))
            (seen (put seen idx none))
            (extra (put extra idx none)))
    (contract keep)
    (effects begin journal-append journal-sync commit (sql-begin s) (emit jobs put in_tx) (emit jobs put in_tx) (sql-commit s))
    (out (got none) (cnt 0))
    (slots (jobs put none (some (record (x 0) (m (enum mode idle)))))))
  (transition peek
    (guard (and (ne (get seen idx) (get seen 0))
                (le (get-or (field (get slots idx) hold) 0) 500)
                (case (get extra idx) (some true) (none false))))
    (update (extra (put extra idx none)))
    (contract keep)
    (effects begin journal-append journal-sync commit (sql-begin s) (emit jobs put in_tx) (emit jobs put in_tx) (sql-commit s))
    (out (got none) (cnt 1))
    (slots (jobs put (get extra idx)))))
