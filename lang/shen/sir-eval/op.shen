\\ sir-eval, ops (G2S-07; G2S-DAG row G2S-07, OPEN 9 answered yes; G2S-DESIGN §0.2; INTEGRATION §6.2 L3).
\\ tcb-report class: checked (a test oracle; no Shen result raises a status). Differential: L3,
\\ compiler/lang/g2s-kx.rkt --suite l3 (byte-equal to compiler/lang/l3-loop.rkt, the test-only stepping
\\ loop whose Req trace is a path of op-elab's op machine, over every flag valuation, lock answer, port
\\ failure and pipeline outcome of specs/c7-shaped.g2s.shen, and over the replayable fg-f4 traces).
\\ Mutant: checks/mutants/SM-6.patch (a NULL lock answer read as acquired).
\\
\\ Input: the module's S-IR (machine.shen's sir.module-forms, the Shen reader's datums) and the harness's
\\ data file: l2.dschema (the DML schema), l3.db0 (the seeded database [Tables Counters]), l3.coll and
\\ l3.literals (the codec keys of the op's string literals, precomputed: no collation table is read
\\ here), l3.cases. Queries and DML are q.shen's (Q-conc); this file adds the statement level.
\\ Meaning (the L3 reading, one request per case):
\\   pipeline  each step passes unless the case fails it ([pipe Step Err] -> that error); a dry-run
\\             step with (outer-tx) on a dry request opens the outer transaction `dry`
\\   let-port  the case's answer for the binder, or [port X]: the port's (failure (propagate N)) -> N
\\   read-one  q.shen's rows over the current database; none -> the or-arm
\\   decode-vocab  the first row whose label is key-equal (l3.coll) to the label binds its code
\\   tx        opens txN; its end commits, except on a dry request with no outer transaction, where
\\             it rolls back (the database restored, the identity counters kept, G2-39′)
\\   lock      the case's answer (1, 0 or NULL) for the lock; (some-is got 1) is false on NULL
\\   DML       q.shen's insert / update-present; an SQL error goes to the on-arm, or to the enclosing
\\             swallow (which then binds its defaults), else is refused
\\   swallow   names bound inside do not flow on, but its (default v e) names: the body's v, or e
\\             when the body was caught (SW-2)
\\   emit      dropped on a dry request when the port suppresses dry-run, else one Req
\\   collect-errors  every check runs; a fail in a check ends that check; any error -> the first
\\             check's error with every check's fail arguments, else the then-block
\\   respond / fail / abort  the response; every open transaction is then rolled back, innermost first
\\ Every function here dispatches on its first argument and recurses on a strictly smaller list or
\\ statement, so a run terminates; nothing is searched or saturated (no relation is recursive).
\\ Loaded with (tc -) after int64.shen, printer.shen, forms.shen, sir.shen, machine.shen and q.shen.
\\
\\   (g2s.sir-begin) -l MODULE -l DATA (op.l3-run "OUT")   -> prints "L3 cases=N inferences=I"

(set l3.db0 [[] []])
(set l3.coll utf8mb4_unicode_ci)
(set l3.literals [])
(set l3.cases [])
(set op.forms [])

(define op.refuse S X -> (simple-error (cn "l3.refuse: " (cn S (cn " " (g2s.print-sir X))))))

\\ ---- strings
(define op.s
  [] -> ""
  [X | Xs] -> (cn (op.s1 X) (op.s Xs)))
(define op.s1
  X -> X where (string? X)
  X -> (str X) where (symbol? X)
  X -> (str X) where (integer? X)
  X -> (op.refuse "a line part" X))
(define op.show
  unit -> "unit"
  V -> (q.show V))
(define op.join
  _ [] -> ""
  Sep [X] -> X
  Sep [X | Xs] -> (cn X (cn Sep (op.join Sep Xs))))

\\ ---- state [Env Db Stack Lines N]: Env [[X V] ...], Stack [[T Db0] ...] innermost first, Lines newest first
(define op.line L [Env Db Stack Lines N] -> [Env Db Stack [L | Lines] N])
(define op.bind X V [Env Db Stack Lines N] -> [[[X V] | Env] Db Stack Lines N])
(define op.env [Env | _] -> Env)
(define op.db [_ Db | _] -> Db)
(define op.with-env Env [_ | R] -> [Env | R])

\\ ---- context [Dry Fail Lock Answers Check Swallow]
(define op.dry [Dry | _] -> Dry)
(define op.fail-of [_ F | _] -> F)
(define op.lock-ans [_ _ L | _] -> L)
(define op.answer X [_ _ _ As | _] ->
  (let E (q.assq-or X As none) (if (= E none) (op.refuse "no script answer for" X) (head E))))
(define op.in-check? [_ _ _ _ Ck _] -> Ck)
(define op.in-swallow? [_ _ _ _ _ Sw] -> Sw)
(define op.with-check [D F L As _ Sw] -> [D F L As true Sw])
(define op.with-swallow [D F L As Ck _] -> [D F L As Ck true])

\\ ---- the module
(define op.forms-of K -> (sir.heads K (value op.forms)))
(define op.find
  K N [] -> (op.refuse "not in the module" [K N])
  K N [[K N | Fs] | _] -> Fs
  K N [_ | Xs] -> (op.find K N Xs))
(define op.port-clause K P -> (q.clause K (op.find port P (value op.forms))))
(define op.port-status P -> (op.status-of (op.port-clause failure P) P))
(define op.status-of
  [[propagate N]] _ -> N
  _ P -> (op.refuse "a port failure policy not modelled" P))
(define op.suppressed? P -> (= (op.port-clause dry-run P) [suppress]))

\\ ---- expressions
(define op.ev
  N _ -> N where (integer? N)
  [i64 S] _ -> (k.i64-of-string S)
  true _ -> true
  false _ -> false
  unit _ -> unit
  S _ -> (op.literal S) where (string? S)
  [ctor none] _ -> null
  [ctor some X] St -> (op.ev X St)
  [enum T C] _ -> (q.enum-code T C)
  [record | Fs] St -> (map (/. F [(head F) (op.ev (head (tail F)) St)]) Fs)
  [and | Es] St -> (op.and Es St)
  [or | Es] St -> (op.or Es St)
  [not E] St -> (not (op.bool (op.ev E St)))
  [if C A B] St -> (if (op.bool (op.ev C St)) (op.ev A St) (op.ev B St))
  [some-is X K] St -> (op.some-is (op.ev X St) (op.ev K St))
  [get-or X D] St -> (op.get-or (op.ev X St) D St)
  [blank? X] St -> (op.blank? (op.ev X St))
  [trim X] St -> (op.trim (op.ev X St))
  [today-of X] St -> (op.today (op.ev X St))
  [F | As] St -> (op.call F (map (/. A (op.ev A St)) As)) where (symbol? F)
  X St -> (op.lookup X (op.env St)) where (symbol? X)
  X _ -> (op.refuse "no L3 meaning for" X))
(define op.bool
  true -> true
  false -> false
  V -> (op.refuse "a guard value" V))
(define op.and
  [] _ -> true
  [E | Es] St -> (if (op.bool (op.ev E St)) (op.and Es St) false))
(define op.or
  [] _ -> false
  [E | Es] St -> (if (op.bool (op.ev E St)) true (op.or Es St)))
\\ the lock answer: NULL is not acquired
(define op.some-is
  null _ -> false
  V K -> (= V K))
(define op.get-or
  null D St -> (op.ev D St)
  V _ _ -> V)
(define op.ws? C -> (element? C [32 9 10 13 0 11]))
(define op.blank?
  [t Cps _] -> (op.all-ws? Cps)
  V -> (op.refuse "blank? of a non-text value" V))
(define op.all-ws?
  [] -> true
  [C | Cs] -> (and (op.ws? C) (op.all-ws? Cs)))
\\ the inputs arrive decoded (codec-ref's job): a trim that would change a value is refused
(define op.trim
  [t Cps K] -> [t Cps K] where (op.trimmed? Cps)
  V -> (op.refuse "trim changes a value" V))
(define op.trimmed?
  [] -> true
  [C | Cs] -> (and (not (op.ws? C)) (not (op.ws? (op.last C Cs)))))
(define op.last
  C [] -> C
  _ [C | Cs] -> (op.last C Cs))
(define op.today
  [t Cps _] -> [t (q.take-n 10 Cps) []]
  V -> (op.refuse "today-of a non-text value" V))
(define op.literal S ->
  (let E (q.assq-or S (value l3.literals) none)
    (if (= E none) [t (tail (g2s.text-cps S)) []] (head E))))
\\ a dotted name: the record field of a bound name
(define op.lookup X Env -> (op.fields (op.dots (explode (str X)) "" []) Env))
(define op.dots
  [] Acc Parts -> (reverse [(intern Acc) | Parts])
  ["." | Cs] Acc Parts -> (op.dots Cs "" [(intern Acc) | Parts])
  [C | Cs] Acc Parts -> (op.dots Cs (cn Acc C) Parts))
(define op.fields [B | Fs] Env -> (op.field-path Fs (op.look B Env)))
(define op.look
  X [] -> (op.refuse "unbound name" X)
  X [[X V] | _] -> V
  X [_ | Env] -> (op.look X Env))
(define op.field-path
  [] V -> V
  [F | Fs] R -> (op.field-path Fs (op.look F R)))

\\ defn (machine.shen's sir.call; an option argument as [none] / [some V]) and formatter calls
(define op.call F Vs ->
  (let Fn (op.named F (value sir.fns))
    (if (cons? Fn) (sir.call Fn (op.fn-args (op.fn-arg-types Fn) Vs))
        (op.fmt (op.named F (op.forms-of formatter)) Vs F))))
(define op.named
  _ [] -> []
  F [[K F | R] | _] -> [K F | R]
  F [_ | Xs] -> (op.named F Xs))
(define op.fn-arg-types [fn _ [sig [args | Ts] _] | _] -> Ts)
(define op.fn-args
  [] [] -> []
  [[option _] | Ts] [null | Vs] -> [[none] | (op.fn-args Ts Vs)]
  [[option _] | Ts] [V | Vs] -> [[some V] | (op.fn-args Ts Vs)]
  [_ | Ts] [V | Vs] -> [V | (op.fn-args Ts Vs)])
(define op.fmt
  [] _ F -> (op.refuse "no defn or formatter" F)
  [formatter _ Ps _ Body | _] Vs _ -> [t (op.fe Body (op.zip (map (function head) Ps) Vs)) []])
(define op.zip
  [] [] -> []
  [P | Ps] [V | Vs] -> [[P V] | (op.zip Ps Vs)])
\\ a formatter body, as code points
(define op.fe
  S _ -> (tail (g2s.text-cps S)) where (string? S)
  N _ -> N where (integer? N)
  [concat | Es] B -> (op.concat Es B)
  [to-text E] B -> (tail (g2s.text-cps (k.to-string (op.fe-v E B))))
  [pad-left-nontrunc E N P] B -> (op.pad (op.fe E B) (op.fe N B) (op.fe P B))
  X B -> (op.text-cps (op.look X B)) where (symbol? X)
  E _ -> (op.refuse "a formatter body" E))
(define op.fe-v
  X B -> (op.look X B) where (symbol? X)
  E B -> (op.fe E B))
(define op.text-cps
  [t Cps _] -> Cps
  V -> (op.refuse "a formatter text argument" V))
(define op.concat
  [] _ -> []
  [E | Es] B -> (append (op.fe E B) (op.concat Es B)))
(define op.pad X N P -> (if (<= N (length X)) X (append (q.take-n (- N (length X)) (op.cycle P (- N (length X)))) X)))
(define op.cycle
  _ 0 -> []
  P N -> (append P (op.cycle P (- N 1))))

\\ ---- queries over the current database (q.shen reads l2.db)
(define op.rows Q Vs St ->
  (let Fs (op.find query Q (value op.forms))
       Ps (map (function head) (tail (sir.one params Fs [params])))
       Names (op.result-names (head (tail (sir.one result Fs fail))))
       Db (set l2.db (head (op.db St)))
    (map (/. R (op.zip Names R)) (q.query-rows Q (op.zip Ps (op.arity Q Ps Vs))))))
(define op.arity Q Ps Vs -> (if (= (length Ps) (length Vs)) Vs (op.refuse "query arity" Q)))
(define op.result-names
  [record | Fs] -> (map (function head) Fs)
  R -> (op.refuse "a query result" R))

\\ ---- statements -> [go St] | [end Resp St] | [cerr E Args St] | [serr St]
(define op.stmts
  [] St _ -> [go St]
  [S | Ss] St C -> (op.next (op.st S St C) Ss C))
(define op.next
  [go St] Ss C -> (op.stmts Ss St C)
  R _ _ -> R)
(define op.scoped
  [go St] St0 -> [go (op.with-env (op.env St0) St)]
  R _ -> R)

(define op.st
  [let X E] St _ -> [go (op.bind X (op.ev E St) St)]
  [seq | Ss] St C -> (op.stmts Ss St C)
  [let-port X P O A] St C -> (op.let-port X P O (op.ev A St) St C)
  [read-one X Q Args | More] St C -> (op.read-one X Q (op.rows Q (map (/. A (op.ev A St)) Args) St) More St C)
  [read-page | _] _ _ -> (op.refuse "read-page is not an L3 statement" read-page)
  [decode-vocab X _ L [Q | Args] | More] St C ->
    (op.vocab X Q (op.label-row (op.ev L St) (op.rows Q (map (/. A (op.ev A St)) Args) St)) More St C)
  [when E | Ss] St C -> (if (op.bool (op.ev E St)) (op.scoped (op.stmts Ss St C) St) [go St])
  [unless E | Ss] St C -> (if (op.bool (op.ev E St)) [go St] (op.scoped (op.stmts Ss St C) St))
  [if E S1 S2] St C -> (op.scoped (op.st (if (op.bool (op.ev E St)) S1 S2) St C) St)
  [tx | Cs] St C -> (op.tx (op.tx-body Cs) St C)
  [lock X L K] St C -> (op.lock X L (op.ev K St) (op.lock-ans C) St)
  [insert X T [values | Vs] | Cls] St C ->
    (op.dml insert X T (q.dml-insert (op.db St) T (map (function head) Vs)
                                     (map (/. V (op.ev (head (tail V)) St)) Vs) [clock 0]) Cls St C)
  [update-present X T [where P] [assign | As] | Cls] St C ->
    (op.dml update-present X T (q.update update-present (op.db St) T P
                                         As
                                         [] (op.scope St)) Cls St C)
  [swallow | Cs] St C -> (op.swallow (head (q.clause as Cs)) (op.defaults Cs) (op.swallow-body Cs) St C)
  [emit P O A [phase Ph]] St C -> (op.emit P O Ph (op.ev A St) St C)
  [collect-errors _ | Cs] St C -> (op.checks (op.check-bodies Cs) (q.clause then Cs) St C [])
  [fail E | Args] St C -> (if (op.in-check? C) [cerr E Args St] [end [error E Args] St])
  [abort | _] St _ -> [end [abort] St]
  [respond N Body | _] St _ -> [end [status N (op.ev Body St)] St]
  S _ _ -> (op.refuse "no L3 meaning for the statement" S))

(define op.let-port X P O _ St C ->
  (if (= (op.fail-of C) [port X])
      [end [status (op.port-status P) unit] (op.line (op.s ["REQ port " P " " O " " X " -> failure"]) St)]
      (let V (op.answer X C)
        [go (op.bind X V (op.line (op.s ["REQ port " P " " O " " X " -> " (op.show V)]) St))])))

(define op.read-one
  X Q [] More St C -> (op.or-arm (q.clause or More) X (op.line (op.s ["REQ query " Q " " X " -> none"]) St) C)
  X Q [R | _] _ St _ -> [go (op.bind X R (op.line (op.s ["REQ query " Q " " X " -> row"]) St))])
(define op.or-arm
  [] X _ _ -> (op.refuse "no row and no or-arm for" X)
  Arm _ St C -> (op.stmts Arm St C))
(define op.label-row
  _ [] -> none
  L [R | Rs] -> (if (q.key= [text (value l3.coll)] L (head (tail (head R)))) R (op.label-row L Rs)))
(define op.vocab
  X Q none More St C -> (op.or-arm (q.clause or More) X (op.line (op.s ["REQ query " Q " " X " -> none"]) St) C)
  X Q [_ [_ Code] | _] _ St _ -> [go (op.bind X Code (op.line (op.s ["REQ query " Q " " X " -> row"]) St))])

(define op.tx-body
  [] -> []
  [[on-env | _] | Cs] -> (op.tx-body Cs)
  [S | Cs] -> [S | (op.tx-body Cs)])
(define op.tx Body [Env Db Stack Lines N] C ->
  (let T (cn "tx" (str (+ N 1)))
    (op.tx-close T (op.stmts Body [Env Db [[T Db] | Stack] [(cn "REQ begin " T) | Lines] (+ N 1)] C) C)))
(define op.tx-close
  T [go [Env Db [[_ Db0] | Outer] Lines N]] C ->
    (if (and (= (op.dry C) 1) (= Outer []))
        [go [Env (q.keep-counters Db Db0) Outer [(cn "REQ rollback " T) | Lines] N]]
        [go [Env Db Outer [(cn "REQ commit " T) | Lines] N]])
  _ R _ -> R)

(define op.lock X L Key A St ->
  [go (op.bind X A (op.line (op.s ["REQ lock " L " " X " " (op.show Key) " -> " (op.show A)]) St))])

(define op.scope St -> (map (/. B [(head B) (head (tail B)) (op.vtype (head (tail B)))]) (op.env St)))
(define op.vtype
  V -> int where (q.int? V)
  [t _ _] -> text
  _ -> bool)
(define op.dml
  K X T [ok A L Post] _ St _ ->
    [go (op.bind X [[affected A] [last-id L]]
                 (op.line (op.s ["REQ dml " K " " T " " X " -> ok " A " " (op.show L)]) (op.put-db Post St)))]
  K X T [err S Post] Cls St C ->
    (op.dml-err (q.clause on Cls)
                (op.line (op.s ["REQ dml " K " " T " " X " -> err " (op.join "," (map (function str) S))]) (op.put-db Post St)) C))
(define op.put-db Db [Env _ Stack Lines N] -> [Env Db Stack Lines N])
(define op.dml-err
  [[sql-err _] | Arm] St C -> (op.stmts Arm St C)
  [] St C -> (if (op.in-swallow? C) [serr St] (op.refuse "a DML error with no on-arm outside a swallow" []))
  On _ _ -> (op.refuse "an on clause" On))

(define op.defaults
  [] -> []
  [[default X E] | Cs] -> [[X E] | (op.defaults Cs)]
  [_ | Cs] -> (op.defaults Cs))
(define op.swallow-body
  [] -> []
  [[as | _] | Cs] -> (op.swallow-body Cs)
  [[catches | _] | Cs] -> (op.swallow-body Cs)
  [[default | _] | Cs] -> (op.swallow-body Cs)
  [S | Cs] -> [S | (op.swallow-body Cs)])
(define op.swallow As Ds Body St C -> (op.swallow-out (op.stmts Body St (op.with-swallow C)) As Ds St))
(define op.swallow-out
  [go St2] _ Ds St -> [go (op.bind-from Ds (op.env St2) (op.with-env (op.env St) St2))]
  [serr St2] As Ds St -> [go (op.bind-eval Ds St (op.line (op.s ["SWALLOW " As]) (op.with-env (op.env St) St2)))]
  R _ _ _ -> R)
(define op.bind-from
  [] _ St -> St
  [[X _] | Ds] Env St -> (op.bind-from Ds Env (op.bind X (op.look X Env) St)))
(define op.bind-eval
  [] _ St -> St
  [[X E] | Ds] St0 St -> (op.bind-eval Ds St0 (op.bind X (op.ev E St0) St)))

(define op.emit P O Ph _ St C ->
  (if (and (= (op.dry C) 1) (op.suppressed? P)) [go St]
      [go (op.line (op.s ["REQ emit " P " " O " " Ph]) St)]))

(define op.check-bodies
  [] -> []
  [[check _ | Ss] | Cs] -> [Ss | (op.check-bodies Cs)]
  [_ | Cs] -> (op.check-bodies Cs))
(define op.checks
  [] Then St C [] -> (op.stmts Then St C)
  [] _ St _ Errs -> [end [errors (reverse Errs)] St]
  [Ck | Cks] Then St C Errs -> (op.check-next (op.stmts Ck St (op.with-check C)) Cks Then C Errs))
(define op.check-next
  [go St2] Cks Then C Errs -> (op.checks Cks Then St2 C Errs)
  [cerr E Args St2] Cks Then C Errs -> (op.checks Cks Then St2 C [[E Args] | Errs])
  R _ _ _ _ -> R)

\\ ---- the pipeline, the response, the post-state
(define op.pipe
  [] St C Body -> (op.top (op.stmts Body St C))
  [[dry-run | Opts] | Ps] St C Body ->
    (if (and (= (op.dry C) 1) (element? [outer-tx] Opts))
        (op.pipe Ps (op.open-dry St) C Body)
        (op.pipe Ps St C Body))
  [[Step | _] | Ps] St C Body -> (op.pipe-step (op.fail-of C) Step Ps St C Body))
(define op.open-dry [Env Db Stack Lines N] -> [Env Db [["dry" Db] | Stack] ["REQ begin dry" | Lines] N])
(define op.pipe-step
  [pipe Step E] Step _ St _ _ -> [[error E []] (op.line (op.s ["PIPE " Step " -> " E]) St)]
  _ _ Ps St C Body -> (op.pipe Ps St C Body))
(define op.top
  [end Resp St] -> [Resp St]
  [go _] -> (op.refuse "the body ends with no response" [])
  [K | _] -> (op.refuse "outside its construct" K))
\\ a response closes every open transaction, innermost first (the database restored, counters kept)
(define op.close
  [Env Db [] Lines N] -> [Env Db [] Lines N]
  [Env Db [[T Db0] | Stack] Lines N] -> (op.close [Env (q.keep-counters Db Db0) Stack [(cn "REQ rollback " T) | Lines] N]))
(define op.resp-line
  [status N V] -> (op.s ["RESP status " N " " (op.show V)])
  [error E Args] -> (cn (op.s ["RESP error " E]) (op.args Args))
  [errors [[E A] | Es]] -> (cn (op.s ["RESP error " E]) (op.arg-lists [[E A] | Es]))
  [abort] -> "RESP abort")
(define op.args
  [] -> ""
  [A | As] -> (cn " " (cn (g2s.print-sir A) (op.args As))))
(define op.arg-lists
  [] -> ""
  [[_ A] | Es] -> (cn " |" (cn (op.args A) (op.arg-lists Es))))
(define op.dump Db -> (append (op.dump-rows (map (function head) (value l2.dschema)) (head Db))
                              (map (/. C (cn "COUNTER " (cn (str (head C)) (cn " " (k.to-string (tail C))))))
                                   (q.sort-counters (head (tail Db))))))
(define op.dump-rows
  [] _ -> []
  [T | Ts] Tables -> (append (map (/. R (cn "ROW " (cn (str T) (cn " " (op.join "|" (map (function op.show) R))))))
                                  (q.assq-or T Tables []))
                             (op.dump-rows Ts Tables)))

\\ a case [Name Dry Fail Lock Inputs Answers] -> its lines; G2S-08′: a case may carry its own seeded
\\ database [Name Dry Fail Lock Inputs Answers Db] (a replayed X1 model), and after the post-state
\\ come the X3 lines of inv.shen (inv.x3-lines, none unless l3.x3-about names an op)
(define op.case-lines
  [N Dry Fail Lock Inputs Answers Db] -> (do (set l3.db0 Db) (op.case-lines [N Dry Fail Lock Inputs Answers]))
  [_ Dry Fail Lock Inputs Answers] ->
  (let Op (head (op.forms-of op))
       Cs (tail (tail Op))
       C [Dry Fail Lock Answers false false]
       St0 [Inputs (value l3.db0) [] [] 0]
       R (op.pipe (q.clause pipeline Cs) St0 C (q.clause body Cs))
       St (op.close (head (tail R)))
    (append (reverse (head (tail (tail (tail St)))))
            [(op.resp-line (head R)) | (append (op.dump (op.db St)) (inv.x3-lines (head R) St))] ["END"])))
\\ l3.db0 is restored after every case, so a case's own Db never leaks into the next (as the loop's
\\ parameterize)
(define op.case-out C ->
  (let Db0 (value l3.db0)
       Out (trap-error (op.case-lines C) (/. E [(cn "ERROR " (sir.one-line (error-to-string E)))]))
       Reset (set l3.db0 Db0)
    Out))
(define op.run-cases
  [] K _ -> K
  [C | Cs] K S -> (do (q.emit S (q.prefix (cn (str K) " ") (op.case-out C))) (op.run-cases Cs (+ K 1) S)))
(define op.l3-run Out ->
  (let I0 (inferences)
       Fs (set op.forms (sir.module-forms))
       Q (set q.forms Fs)
       Qf (set q.qfns (map (/. X (tail X)) (sir.heads qfn Fs)))
       Fns (set sir.fns (sir.heads fn Fs))
       Tys (set sir.types (sir.heads type Fs))
       S (open Out out)
       K (op.run-cases (value l3.cases) 0 S)
       Closed (close S)
    (do (pr (cn "L3 cases=" (cn (str K) (cn " inferences=" (str (- (inferences) I0))))) (stoutput)) (nl) K)))
