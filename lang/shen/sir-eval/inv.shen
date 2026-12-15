\\ sir-eval, invariant claims: X3 (G2S-08′; G2S-DAG row G2S-08, G2-DAG-PG row G2S-08′; G2S-DESIGN §4.2).
\\ tcb-report class: checked (a test oracle; no Shen result raises a status). Differential: X3,
\\ compiler/lang/g2s-kx.rkt --suite l3 (every L3 case's X3 lines, byte-equal to compiler/lang/l3-loop.rkt's,
\\ which reads the same claims through compiler/lang/inv-x1.rkt's claim-holds, X1's own reading).
\\ Mutant: checks/mutants/INV-S1.patch (implies read as and).
\\
\\ Input: op.shen's state after a case's response. For each invariant of the Shen-read module whose
\\ (about ...) is (value l3.x3-about) and whose shape is not trace, one line
\\   X3 <name> A=<T|F> [P=<T|F>] [C=<T|F> [W:<hole>=<T|F> ...]]
\\ A: every assume. When A: P, the claim on the pre-state (inductive only), and C, the claim on the
\\ post-state. When A, not C and (inductive) P: each witness. A run that refuses prints
\\ "X3 <name> ERROR". Meaning (K11, the claim language):
\\   and / or     2-valued, left to right, stopping at the first F / T
\\   implies      the consequent only when the antecedent holds
\\   true? false? unknown?   of the 3VL predicate (q.pr), over the op's locals (a bound record's fields
\\                as NAME.FIELD) and the bound row variables (q.from: ALIAS.COLUMN)
\\   forall-row / exists-row  over the rows of the table in pre (l3.db0) or post (the case's final db)
\\   unique T (group G) (key K) (where W)  no two rows, each with W tt, whose G and K compare tt
\\                at the column types (the key under the column collation), in the state read
\\   (= (rows T S1) (rows T S2))  the two row lists are equal, in order
\\   responds N   the response's status: a status response's N, an error's http-error status
\\   responds-error E   the first error's tag
\\   reaches K L  a "REQ dml K <table> L -> " line (K insert / update-present), or a "REQ emit L " line
\\   tenant-param P  P is in (value l3.x3-tparams), the tenant params the L3 data sets ([] unless the
\\                prep label sets has-issue-name-unique: as-is+name-index)
\\   any other form: the 3VL predicate, tt
\\ Every function dispatches on its first argument and recurses on a strictly smaller list or form, so
\\ an evaluation terminates; nothing is searched (no relation is recursive).
\\ Loaded with (tc -) after op.shen.

(set l3.x3-about none)
(set l3.x3-tparams [])
(set l3.text-keys [])

(define inv.x3-lines Resp St ->
  (inv.lines-of (inv.wanted (value l3.x3-about) (sir.heads invariant (value op.forms))) Resp St))
(define inv.wanted
  _ [] -> []
  A [I | Is] -> [I | (inv.wanted A Is)] where (inv.about? A I)
  A [_ | Is] -> (inv.wanted A Is))
(define inv.about? A [invariant _ | Cs] -> (and (= [A] (q.clause about Cs)) (not (= [trace] (q.clause shape Cs)))))
(define inv.lines-of
  [] _ _ -> []
  [I | Is] Resp St -> [(inv.line I Resp St) | (inv.lines-of Is Resp St)])
(define inv.line [invariant N | Cs] Resp St ->
  (trap-error (cn (cn "X3 " (str N)) (inv.verdict Cs (inv.cx (op.env St) (op.db St) Resp (inv.st-lines St))))
              (/. E (cn (cn "X3 " (str N)) " ERROR"))))
(define inv.st-lines [_ _ _ Lines _] -> Lines)

\\ a context [Env Cur Pre Post Resp Lines]: Env the q-style bindings [Name Value Type]
(define inv.cx Env Db Resp Lines -> [(inv.locals Env) post (inv.key-tables (head (value l3.db0))) (inv.key-tables (head Db)) Resp Lines])
\\ a text the op computed (a formatter output) carries no codec key: Shen computes none (G2S-DESIGN
\\ §3), so the claim reading takes it from l3.text-keys, the loop's keys of every formatter output
(define inv.key-tables
  [] -> []
  [[T | Rows] | Ts] -> [[T | (map (/. R (map (function inv.keyed) R)) Rows)] | (inv.key-tables Ts)])
(define inv.keyed
  [t Cps []] -> [t Cps (inv.keys-of Cps (value l3.text-keys))]
  V -> V)
(define inv.keys-of
  _ [] -> []
  Cps [[t Cps Ks] | _] -> Ks
  Cps [_ | Vs] -> (inv.keys-of Cps Vs))
(define inv.with-env E [_ Cur Pre Post Resp Lines] -> [E Cur Pre Post Resp Lines])
(define inv.with-cur Cur [E _ Pre Post Resp Lines] -> [E Cur Pre Post Resp Lines])
(define inv.env [E | _] -> E)
(define inv.cur [_ Cur | _] -> Cur)
(define inv.tables
  pre [_ _ Pre | _] -> Pre
  post [_ _ _ Post | _] -> Post)
(define inv.resp [_ _ _ _ Resp _] -> Resp)
(define inv.lns [_ _ _ _ _ Lines] -> Lines)

\\ the op's locals, newest first: a record binds NAME.FIELD per field
(define inv.locals
  [] -> []
  [[X V] | Env] -> (append (inv.local (inv.record? V) X V) (inv.locals Env)))
(define inv.local
  true X V -> (map (/. F [(q.dot X (head F)) (inv.keyed (head (tail F))) (op.vtype (head (tail F)))]) V)
  false X V -> [[X (inv.keyed V) (op.vtype V)]])
(define inv.record?
  [[F _] | _] -> (symbol? F)
  _ -> false)

(define inv.verdict Cs Cx ->
  (let A (inv.all (q.clause assume Cs) Cx)
    (cn (cn " A=" (inv.tf A)) (inv.after A Cs Cx))))
(define inv.after
  false _ _ -> ""
  true Cs Cx -> (inv.claims (= [inductive] (q.clause shape Cs)) (head (q.clause claim Cs)) Cs Cx))
(define inv.claims
  true Claim Cs Cx -> (let P (inv.prop Claim (inv.with-cur pre Cx))
                        (cn (cn " P=" (inv.tf P)) (inv.post P Claim Cs Cx)))
  false Claim Cs Cx -> (inv.post true Claim Cs Cx))
(define inv.post
  false _ _ _ -> ""
  true Claim Cs Cx -> (let C (inv.prop Claim Cx)
                        (cn (cn " C=" (inv.tf C)) (inv.ws C (inv.witnesses (q.clause expect Cs)) Cx))))
(define inv.witnesses
  [[counterexample | Ws]] -> Ws
  _ -> [])
(define inv.ws
  true _ _ -> ""
  false [] _ -> ""
  false [[witness H W] | Ws] Cx -> (cn (cn (cn " W:" (str H)) (cn "=" (inv.tf (inv.prop W Cx)))) (inv.ws false Ws Cx)))
(define inv.tf true -> "T"  false -> "F")

\\ ---- props
(define inv.prop
  [and | Ps] Cx -> (inv.all Ps Cx)
  [or | Ps] Cx -> (inv.any Ps Cx)
  [not P] Cx -> (not (inv.prop P Cx))
  [implies A B] Cx -> (inv.implies (inv.prop A Cx) B Cx)
  [true? E] Cx -> (= tt (inv.pr E (inv.env Cx)))
  [false? E] Cx -> (= ff (inv.pr E (inv.env Cx)))
  [unknown? E] Cx -> (= uu (inv.pr E (inv.env Cx)))
  [forall-row R T S B] Cx -> (inv.forall B (inv.rows R T S Cx) Cx)
  [exists-row R T S B] Cx -> (inv.exists B (inv.rows R T S Cx) Cx)
  [unique T [group G] [key K] [where W]] Cx -> (inv.unique G K W (inv.bare-rows T (inv.cur Cx) Cx) Cx)
  [= [rows T S1] [rows T S2]] Cx -> (= (q.assq-or T (inv.tables S1 Cx) []) (q.assq-or T (inv.tables S2 Cx) []))
  [responds N] Cx -> (= N (inv.status (inv.resp Cx)))
  [responds-error E] Cx -> (= E (inv.etag (inv.resp Cx)))
  [reaches K L] Cx -> (inv.reached? (inv.needle K L) (inv.lns Cx))
  [tenant-param P] _ -> (element? P (value l3.x3-tparams))
  E Cx -> (= tt (inv.pr E (inv.env Cx))))
(define inv.all
  [] _ -> true
  [P | Ps] Cx -> (if (inv.prop P Cx) (inv.all Ps Cx) false))
(define inv.any
  [] _ -> false
  [P | Ps] Cx -> (if (inv.prop P Cx) true (inv.any Ps Cx)))
(define inv.implies
  false _ _ -> true
  true B Cx -> (inv.prop B Cx))

\\ a 3VL predicate of the claim language: q.pr, after every formatter call in it (n5's
\\ (issue-name code.code seq)) is the op's formatter (op.fmt) on its arguments' values, bound as a
\\ fresh local (q.pr reads no formatter). The walk is structural over the finite form.
(define inv.pr E Env -> (let P (inv.lift E Env) (q.pr (fst P) (snd P))))
(define inv.lift
  [F | As] Env -> (inv.lift-fmt F (map (/. A (fst (q.ev A Env))) As) Env) where (inv.formatter? F)
  [E | Es] Env -> (inv.lift-list [E | Es] Env)
  E Env -> (@p E Env))
(define inv.lift-list
  [] Env -> (@p [] Env)
  [E | Es] Env -> (let P (inv.lift E Env)
                       Q (inv.lift-list Es (snd P))
                    (@p [(fst P) | (fst Q)] (snd Q))))
(define inv.lift-fmt F Vs Env ->
  (let V (inv.keyed (op.fmt (op.named F (op.forms-of formatter)) Vs F))
       X (intern (cn "inv-fmt-" (str (length Env))))
    (@p X [[X V (op.vtype V)] | Env])))
(define inv.formatter? F -> (and (symbol? F) (cons? (op.named F (op.forms-of formatter)))))

\\ the rows of T in state S as row environments: ALIAS.COLUMN (q.from) or the bare column names
(define inv.rows R T S Cx -> (do (set l2.db (inv.tables S Cx)) (q.from T R)))
(define inv.bare-rows T S Cx ->
  (let Cols (q.cols T)
       Ns (map (function head) Cols)
       Ts (map (/. Cd (head (tail Cd))) Cols)
    (map (/. Vs (q.zip3 Ns Vs Ts)) (q.assq-or T (inv.tables S Cx) []))))
(define inv.forall
  _ [] _ -> true
  B [Re | Rs] Cx -> (if (inv.prop B (inv.with-env (append Re (inv.env Cx)) Cx)) (inv.forall B Rs Cx) false))
(define inv.exists
  _ [] _ -> false
  B [Re | Rs] Cx -> (if (inv.prop B (inv.with-env (append Re (inv.env Cx)) Cx)) true (inv.exists B Rs Cx)))
\\ no pair (an earlier row, a later row) both in W whose G and K compare tt
(define inv.unique
  _ _ _ [] _ -> true
  G K W [R | Rs] Cx -> (if (and (inv.in? W R Cx) (inv.clash? G K W R Rs Cx)) false (inv.unique G K W Rs Cx)))
(define inv.clash?
  _ _ _ _ [] _ -> false
  G K W R [S | Ss] Cx -> (if (and (inv.in? W S Cx) (inv.same? G R S) (inv.same? K R S)) true (inv.clash? G K W R Ss Cx)))
(define inv.in? W R Cx -> (= tt (q.pr W (append R (inv.env Cx)))))
(define inv.same? C R S -> (let X (q.look C R) Y (q.look C S) (= tt (q.cmp-v eq (fst X) (fst Y) (snd X)))))

\\ ---- the response and the request lines
(define inv.status
  [status N _] -> N
  [error E _] -> (inv.http E)
  [errors [[E _] | _]] -> (inv.http E)
  [abort] -> 0)
(define inv.http E -> (head (q.clause status (op.find http-error E (value op.forms)))))
(define inv.etag
  [error E _] -> E
  [errors [[E _] | _]] -> E
  _ -> none)
(define inv.needle
  emit L -> [prefix (explode (cn "REQ emit " (cn (str L) " ")))]
  K L -> [infix (explode (cn "REQ dml " (cn (str K) " "))) (explode (cn " " (cn (str L) " -> ")))])
(define inv.reached?
  _ [] -> false
  N [L | Ls] -> (if (inv.match? N (explode L)) true (inv.reached? N Ls)))
(define inv.match?
  [prefix P] Cs -> (q.prefix? P Cs)
  [infix P I] Cs -> (and (q.prefix? P Cs) (q.window Cs I)))
