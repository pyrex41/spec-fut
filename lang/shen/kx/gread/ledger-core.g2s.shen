\\ ledger-core.g2s.shen -- the G2S-04b typed-core fixture (G2S-DAG row G2S-04b). tcb-report class: out
\\ (test input, never evidence). specs/ledger.json re-expressed as a K10 machine; suite core
\\ (compiler/lang/g2s-kx.rkt) requires dsl-read's typed core of it to give kir-sig's sig of ledger.json
\\ (type slots erased) and ledger.json's transition rows exactly. Suite gread reads it with both readers.
\\ Not specs/ledger.g2s.shen, which G2S-05 authors (G2S-04c compares that one).

(spec-module ledger-core (language g2s 1))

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
