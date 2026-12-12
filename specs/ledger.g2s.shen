\\ ledger.g2s.shen -- the ledger, v1 and v2, as K10 machines (G2S-05; G2S-DAG rows G2S-05, G2S-04c).
\\ tcb-report class: spec-source (hash-pinned evidence input, not code). specs/ledger.json is machine
\\ `ledger`; specs/ledger-v2.json is machine `ledger-v2` (v1 plus the transfer limit amount <= 100).
\\ L0 (compiler/lang/g2s-kx.rkt --suite l0): sir-eval (lang/shen/sir-eval/machine.shen) over the S-IR
\\ the Shen reader builds from this file, and k-step D-conc over dsl-read's typed core of it, must
\\ both give oracle-expected byte for byte on the golden-pinned corpora (checks/golden/ledger-v1.sha256,
\\ ledger-v2.sha256). G2S-04c compares its typed core with the JSON specs structurally.
\\ The int64 bound is written (i64 "...") (G2S-DESIGN §1.2: a bare 2^63-1 token reads as a float).

(spec-module ledger (language g2s 1))

(type cell (int 64 signed (min 0) (max (i64 "9223372036854775807"))))
(type flag (int 64 signed (min 0) (max 1)))

(machine ledger
  (state (balances (array cell 4) (diag balance) (conserved amount))
         (frozen (array flag 4) (diag frozen)))
  (selector event)
  (input (from i64) (to i64) (amount i64))
  (reject -1)
  (contracts (preserve 0) (credit 1) (debit -1))
  (transition deposit
    (guard (and (le 0 to) (le to 3) (gt amount 0)
                (le (get balances 0) (i64 "9223372036854775807"))
                (le (get balances 1) (sub (i64 "9223372036854775807") (get balances 0)))
                (le (get balances 2) (sub (sub (i64 "9223372036854775807") (get balances 0)) (get balances 1)))
                (le (get balances 3) (sub (sub (sub (i64 "9223372036854775807") (get balances 0)) (get balances 1)) (get balances 2)))
                (le amount (sub (sub (sub (sub (i64 "9223372036854775807") (get balances 0)) (get balances 1)) (get balances 2))
                                (get balances 3)))))
    (update (balances (put balances to (add (get balances to) amount))))
    (contract credit)
    (effects begin journal-append journal-sync commit))
  (transition withdraw
    (guard (and (le 0 from) (le from 3) (eq (get frozen from) 0) (gt amount 0) (le amount (get balances from))))
    (update (balances (put balances from (sub (get balances from) amount))))
    (contract debit)
    (effects begin journal-append journal-sync commit))
  (transition transfer
    (guard (and (le 0 from) (le from 3) (le 0 to) (le to 3) (ne from to) (eq (get frozen from) 0) (gt amount 0)
                (le amount (get balances from)) (le amount (sub (i64 "9223372036854775807") (get balances to)))))
    (update (balances (put (put balances from (sub (get balances from) amount)) to (add (get balances to) amount))))
    (contract preserve)
    (effects begin journal-append journal-sync commit))
  (transition freeze
    (guard (and (le 0 from) (le from 3)))
    (update (frozen (put frozen from 1)))
    (contract preserve)
    (effects begin journal-append journal-sync commit)))

(machine ledger-v2
  (state (balances (array cell 4) (diag balance) (conserved amount))
         (frozen (array flag 4) (diag frozen)))
  (selector event)
  (input (from i64) (to i64) (amount i64))
  (reject -1)
  (contracts (preserve 0) (credit 1) (debit -1))
  (transition deposit
    (guard (and (le 0 to) (le to 3) (gt amount 0)
                (le (get balances 0) (i64 "9223372036854775807"))
                (le (get balances 1) (sub (i64 "9223372036854775807") (get balances 0)))
                (le (get balances 2) (sub (sub (i64 "9223372036854775807") (get balances 0)) (get balances 1)))
                (le (get balances 3) (sub (sub (sub (i64 "9223372036854775807") (get balances 0)) (get balances 1)) (get balances 2)))
                (le amount (sub (sub (sub (sub (i64 "9223372036854775807") (get balances 0)) (get balances 1)) (get balances 2))
                                (get balances 3)))))
    (update (balances (put balances to (add (get balances to) amount))))
    (contract credit)
    (effects begin journal-append journal-sync commit))
  (transition withdraw
    (guard (and (le 0 from) (le from 3) (eq (get frozen from) 0) (gt amount 0) (le amount (get balances from))))
    (update (balances (put balances from (sub (get balances from) amount))))
    (contract debit)
    (effects begin journal-append journal-sync commit))
  (transition transfer
    (guard (and (le 0 from) (le from 3) (le 0 to) (le to 3) (ne from to) (eq (get frozen from) 0) (gt amount 0)
                (le amount (get balances from)) (le amount (sub (i64 "9223372036854775807") (get balances to)))
                (le amount 100)))
    (update (balances (put (put balances from (sub (get balances from) amount)) to (add (get balances to) amount))))
    (contract preserve)
    (effects begin journal-append journal-sync commit))
  (transition freeze
    (guard (and (le 0 from) (le from 3)))
    (update (frozen (put frozen from 1)))
    (contract preserve)
    (effects begin journal-append journal-sync commit)))
