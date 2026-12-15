\\ G2S form macros: the Shen reading of a .g2s.shen module for the typing leg (G2S-03;
\\ G2S-DESIGN §1.3, §1.5, §2.2; DSL-KERNEL K5-K11). Includes the `defn` macro.
\\ tcb-report class: checked. Differential: the KX corpus (compiler/lang/g2s-kx.rkt): every case
\\ is read through these macros, and the verdicts must equal the hand labels in both directions.
\\ Mutant: checks/mutants/DF-1.patch (the defn macro drops the k.fits? guard expansion).
\\
\\ Each top-level form with a Shen schema becomes a typed definition of an S-IR term (the hybrid
\\ probe pattern, design C §1.3): Shen then type-checks the term against terms.shen under (tc +).
\\   defn       -> (define f {sig} clauses), operators renamed onto int64.shen (add -> k.add ...),
\\                 (k.fits? X T) expanded to (k.in? X Lo Hi) with the literal bounds of T
\\   formatter  -> (define g2s.fmt.f {(expr A1 nn) --> ... --> (expr R nn)} V1 ... -> term)
\\   qfn        -> (define g2s.qfn.f {(row T)|(expr A nn) ... --> (pred nl)} ...)
\\   query      -> (define g2s.q.q {aliases... params... --> (rel D)} ...)
\\   op         -> (define g2s.op.o {inputs... --> (stmts out done)} ...), plus g2s.dry.o at
\\                 (in (s dz)) when the pipeline has any (dry-run ...) step (RATIFY W5 k-dry-no-outer (a))
\\   invariant  -> the op's term with (hook claim) before every respond (shapes step, inductive)
\\   syntax     -> stored; uses are substituted (pure template substitution, K5)
\\ G2S-03c: update-present/update-dirty/soft-delete/delete -> [dml X W ...] (g2s.dml; a bare name that
\\ is both a column and in scope is ambiguous, (col C)/(arg X) disambiguate, DECIDE 2026-12-10b; unknown
\\ trailing clauses: no rule), read-page, respond always with a headers slot (unknown respond clauses:
\\ no rule), and a query with (result (page ...)) typed at (keyset-rel Db).
\\ Declarations (type, table, port, http-error, ...) are typed through the instances that
\\ compiler/lang/g2s-decl.rkt generates; here they expand to nothing. The macros are active only
\\ while g2s.active is true (the loader sets it just before the module), so kernel and generated
\\ files are never rewritten.

(set g2s.active false)
(define g2s.on? -> (value g2s.active))

\\ ---- small helpers
(define g2s.assoc _ [] -> []
  K [[K | V] | _] -> V
  K [_ | Al] -> (g2s.assoc K Al))
(define g2s.field K Fs -> (g2s.assoc K Fs))
(define g2s.var N -> (intern (cn "V" (cn (str N) "_"))))
(define g2s.mapcan _ [] -> []
  F [X | Xs] -> (append (F X) (g2s.mapcan F Xs)))

\\ "ms.m" -> [ms m]; kernel names (k.*, g2s.*) are not field accesses
(define g2s.split-dot S -> (g2s.split-dot-h (explode (str S)) "") where (symbol? S)
  _ -> [])
(define g2s.split-dot-h [] _ -> []
  ["." | Cs] Acc -> [(intern Acc) (intern (g2s.implode Cs))] where (and (not (= Acc "")) (and (cons? Cs) (not (or (= Acc "k") (= Acc "g2s")))))
  [C | Cs] Acc -> (g2s.split-dot-h Cs (cn Acc C)))
(define g2s.implode [] -> ""
  [C | Cs] -> (cn C (g2s.implode Cs)))

\\ ---- data -> expression that rebuilds it (variables stay variables)
(define g2s.cx
  [] -> []
  [X | Y] -> [cons (g2s.cx X) (g2s.cx Y)]
  X -> X)

\\ ---- expressions (K7), queries (K8) and claims (K11)
(define g2s.flat Op [] -> []
  Op [[Op | As] | Es] -> (append (g2s.flat Op As) (g2s.flat Op Es))
  Op [E | Es] -> [E | (g2s.flat Op Es)])

(define g2s.kind F -> (trap-error (get F g2s.kind) (/. E none)))

(define g2s.expr
  Env N -> [lit N] where (integer? N)
  Env S -> [lit-text S] where (string? S)
  Env true -> [lit true]
  Env false -> [lit false]
  Env none -> [none]
  Env unit -> [unit]
  Env [i64 S] -> [i64 S]
  Env [dec S] -> [dec S]
  Env [enum T Tag] -> [enum T Tag]
  Env [and | Es] -> [and | (map (g2s.expr Env) (g2s.flat and Es))]
  Env [or | Es] -> [or | (map (g2s.expr Env) (g2s.flat or Es))]
  Env [record | Fs] -> [record | (map (/. F [(head F) (g2s.expr Env (head (tail F)))]) Fs)]
  Env [select R | Fs] -> [g2s.q.select-shape (g2s.expr Env R)] where (g2s.bad-select? Fs)
  Env [select R | Fs] -> [select (g2s.expr Env R) | (map (/. F [(head F) (g2s.expr Env (head (tail F)))]) Fs)]
  Env [left-join R1 [from T A] P] -> [left-join (g2s.expr Env R1) [from T (g2s.sym Env A)]
                                       (g2s.expr [[A | (g2s.on-alias A)] | Env] P)] where (symbol? A)
  Env [aggs | Fs] -> [aggs | (map (/. F [(head F) (g2s.expr Env (head (tail F)))]) Fs)]
  Env [forall-row R T S P] -> [forall-row R T S (g2s.expr Env P)]
  Env [exists-row R T S P] -> [exists-row R T S (g2s.expr Env P)]
  Env [map Rs [row R E]] -> (let R2 (gensym g2s-row)
                               [map (g2s.expr Env Rs) [row R2 (g2s.expr [[R | R2] | (g2s.drop R Env)] E)]]) where (symbol? R)
  Env [F | As] -> [call [fsig F] | (map (g2s.expr Env) As)] where (element? (g2s.kind F) [defn formatter])
  Env [F | As] -> [qfn-call F | (map (g2s.expr Env) As)] where (= (g2s.kind F) qfn)
  Env [col C] -> (g2s.dml-ref Env [col C])
  Env [arg X] -> (g2s.dml-ref Env [arg X])
  Env [F | As] -> [F | (map (g2s.expr Env) As)] where (symbol? F)
  Env S -> (g2s.sym Env S) where (symbol? S)
  Env X -> X)

\\ G2S-03b b-q (twins vs q-rules): a select with no field, or two fields of one name, is a marker with
\\ no typing rule, so REJECT (q-core: project requires a non-empty list of distinct names; mutant QX-2).
\\ Inside a left-join's ON predicate the right alias reads its own table's columns (row T), as q-rules
\\ types ON before the NULL extension: the ON sees it through a second variable (g2s.on-alias, typed
\\ (row T) by g2s.aliases); after the join it is (row-nl T) (mutant QX-1). That variable has no name:
\\ its key [on A] is no symbol, and a name spelt like it REJECTs (g2s.sym), so only ON reaches it.
(define g2s.dups? [] -> false
  [X | Xs] -> (or (element? X Xs) (g2s.dups? Xs)))
(define g2s.bad-select? Fs -> (or (empty? Fs) (g2s.dups? (map (/. F (head F)) Fs))))
(define g2s.on-alias A -> (intern (cn "W" (cn (str A) "_"))))
(define g2s.alias-var [on A] -> (g2s.on-alias A)
  N -> (g2s.var N))

\\ the map row binder R is hygienic: inside E it is renamed to a fresh symbol, so neither an op input
\\ nor a body binder named R (whose Shen hypotheses would stay visible) captures it (KX page-maphyg-*,
\\ mutant KX-13)
(define g2s.drop _ [] -> []
  R [[R | _] | Al] -> (g2s.drop R Al)
  R [B | Al] -> [B | (g2s.drop R Al)])

\\ an unbound name spelt as a Shen variable (upper-case initial) would capture a generated variable
\\ (V<N>_, or the ON-only W<A>_ typed (row T)): it is a marker with no typing rule, so REJECT (KX onalias-*)
(define g2s.sym Env S ->
  (let V (g2s.assoc S Env)
       D (g2s.split-dot S)
    (if (not (= V [])) V
      (if (cons? D) [dot (g2s.sym Env (head D)) (head (tail D))]
        (if (variable? S) [g2s.unbound-name] S)))))

\\ ---- syntax templates (pure substitution, identical in both readers)
(define g2s.subst _ X -> X where (not (cons? X))
  Al [X | Y] -> [(g2s.subst-1 Al X) | (g2s.subst Al Y)])
(define g2s.subst-1 Al X -> (let V (g2s.assoc X Al) (if (= V []) X (head V))) where (symbol? X)
  Al X -> (g2s.subst Al X) where (cons? X)
  _ X -> X)
(define g2s.zip [] [] -> []
  [P | Ps] [A | As] -> [[P A] | (g2s.zip Ps As)])

\\ ---- statements (K9)
(define g2s.stmts Env Ss -> (g2s.mapcan (g2s.stmt Env) Ss))

(define g2s.on-envs [] -> []
  [[on-env E] | Ss] -> [[on-env E] | (g2s.on-envs Ss)]
  _ -> [])
(define g2s.after-on-envs [[on-env _] | Ss] -> (g2s.after-on-envs Ss)
  Ss -> Ss)
(define g2s.defaults [[default V E] | Ss] -> [[default V E] | (g2s.defaults Ss)]
  _ -> [])
(define g2s.after-defaults [[default _ _] | Ss] -> (g2s.after-defaults Ss)
  Ss -> Ss)

(define g2s.stmt
  Env [seq | Ss] -> (g2s.stmts Env Ss)
  Env [Name | Args] -> (let T (get Name g2s.syntax)
                         (g2s.stmts Env [(g2s.subst (g2s.zip (head T) Args) (head (tail T)))]))
                       where (= (g2s.kind Name) syntax)
  Env [let X E] -> [[let X (g2s.expr Env E)]]
  Env [let-port X P Op A] -> [[let-port X P Op (g2s.expr Env A)]]
  Env [read-one X Q As] -> [[read-one X [qcall Q | (map (g2s.expr Env) As)]]]
  Env [read-one X Q As [or | Ss]] -> [[read-one X [qcall Q | (map (g2s.expr Env) As)] [or | (g2s.stmts Env Ss)]]]
  Env [read-page X Q As] -> [[read-page X [qcall Q | (map (g2s.expr Env) As)]]]
  Env [decode-vocab X T L [Q | As] | Opts] -> [[decode-vocab X T (g2s.expr Env L) [qcall Q | (map (g2s.expr Env) As)] | Opts]]
  Env [tx | Ss] -> [[tx [envs | (g2s.on-envs Ss)] (g2s.stmts Env (g2s.after-on-envs Ss))]]
  Env [when C | Ss] -> [[when (g2s.expr Env C) (g2s.stmts Env Ss)]]
  Env [unless C | Ss] -> [[unless (g2s.expr Env C) (g2s.stmts Env Ss)]]
  Env [if C S1 S2] -> [[if (g2s.expr Env C) (g2s.stmt Env S1) (g2s.stmt Env S2)]]
  Env [lock X L K] -> [[lock X L (g2s.expr Env K)]]
  Env [insert X T [values | Vs]] -> [[insert X T [values | (g2s.ivals Env Vs)]]]
  Env [insert X T [values | Vs] [on [sql-err C] | Arm]] -> [[insert X T [values | (g2s.ivals Env Vs)] [on C | (g2s.stmts Env Arm)]]]
  Env [emit P Op A Ph] -> [[emit P Op (g2s.expr Env A) Ph]]
  Env [fail E | As] -> [[fail E | (map (g2s.expr Env) As)]]
  Env [respond S B | Rest] -> [[respond (g2s.expr Env S) (g2s.expr Env B) (g2s.headers Env Rest)]]
  Env [K | R] -> [(g2s.dml Env [K | R])] where (element? K [update-present update-dirty soft-delete delete])
  Env [swallow [as Tag] [catches C] | Rest] ->
    [[swallow [as Tag] [catches C]
              [defaults | (map (/. D [default (head (tail D)) (g2s.expr Env (head (tail (tail D))))]) (g2s.defaults Rest))]
              (g2s.stmts Env (g2s.after-defaults Rest))]]
  Env [collect-errors V | Cs] -> [[collect-errors V (map (g2s.check Env) Cs)]]
  Env S -> [S])

(define g2s.ivals Env Vs -> (map (/. V [(head V) (g2s.expr Env (head (tail V)))]) Vs))

\\ respond: the (headers (NAME E) ...) clause, its values read as expressions, as the slot
\\ [headers | Hs] ((headers) when absent); serialize is codec-only and is not part of the term. The
\\ trailing clauses must be at most one headers and at most one serialize, in any order; anything
\\ else (a misspelling, a second headers) gives the atom g2s.respond.bad-clauses in the slot, which
\\ no respond rule matches (KX twin page-respond-fail).
(define g2s.headers Env Rest ->
  (if (g2s.resp-ok? Rest)
      [headers | (let H (g2s.opt headers Rest) (if (= H []) [] (g2s.ivals Env (tail H))))]
      g2s.respond.bad-clauses))
(define g2s.resp-ok?
  [] -> true
  [[K | _] | Rest] -> (and (not (g2s.head-in? K Rest)) (g2s.resp-ok? Rest)) where (element? K [headers serialize])
  _ -> false)

\\ DML writes other than insert (G2S-03c; DECIDE ruling 2026-12-10). The pre-row is the symbol
\\ g2s.pre (typed (row T) by the g2s-dml rules).
\\ Name resolution (DECIDE ruling 2026-12-10b; no silent precedence either way). Inside `where` and
\\ the value side of assign/touch, a bare name N resolves to
\\   the pre-row column [dot g2s.pre N]  if N is a column of T and not an in-scope name;
\\   the in-scope binding                if N is an in-scope name (an op input or a body binder:
\\                                       let, let-port, read-one, read-page, a DML/insert/lock NAME,
\\                                       ...) and not a column of T;
\\   [g2s.dml.ambiguous-name N]          if it is both: a marker with no typing rule, so REJECT
\\                                       (KX twins upd-where-ambig-*, upd-shadow-*, upd-vshadow-*,
\\                                       upd-lshadow-*; mutants KX-6 column-first, KX-9 in-scope-first).
\\ Explicit forms: (col C) is T's pre-row column C, (arg X) the in-scope binding X (a bare name);
\\ either one naming nothing gives [g2s.dml.unresolved R], which has no rule. Outside a DML clause
\\ (col C) and (arg X) resolve to nothing. An assign/touch LHS is always a column (g2s.ivals leaves it).
\\ Trailing clauses: (touch ...) on update-present/update-dirty/soft-delete and (on (sql-err S) ...),
\\ each at most once; anything else (a misspelling, a second assign, touch on delete) leaves the
\\ statement unexpanded, so it has no rule (KX twins upd-opt-fail, del-touch-fail). Column lists come
\\ from the props file ((put T g2s.columns [...]), compiler/lang/g2s-decl.rkt).
(define g2s.opt
  _ [] -> []
  K [[K | V] | _] -> [K | V]
  K [_ | Os] -> (g2s.opt K Os))
(define g2s.cols T -> (trap-error (get T g2s.columns) (/. E [])))
\\ the DML clause environment: T's columns (bare, ambiguous when also in scope, and as (col C)),
\\ then each in-scope binding as (arg X), then the statement Env
(define g2s.dml-env Env T ->
  (append (map (/. C [C | (g2s.dml-bare Env C)]) (g2s.cols T))
          (append (map (/. C [[col C] dot g2s.pre C]) (g2s.cols T))
                  (append (map (/. B [[arg (head B)] | (tail B)]) Env) Env))))
(define g2s.dml-bare Env C -> (if (= (g2s.assoc C Env) []) [dot g2s.pre C] [g2s.dml.ambiguous-name C]))
(define g2s.dml-ref Env R -> (let V (g2s.assoc R Env) (if (= V []) [g2s.dml.unresolved R] V)))
(define g2s.dml-parse
  [update-present X T [where P] [assign | As] | Opt] -> [X [update update-present T] P As Opt]
  [update-dirty X T [where P] [assign | As] | Opt] -> [X [update update-dirty T] P As Opt]
  [soft-delete X T [where P] | Opt] -> [X [soft-delete T] P [] Opt]
  [delete X T [where P] | Opt] -> [X [delete T] P [] Opt]
  _ -> [])
(define g2s.dml-opt-ok?
  K [touch | _] -> (not (= K delete))
  _ [on [sql-err C] | _] -> (symbol? C)
  _ _ -> false)
(define g2s.head-in? _ [] -> false
  H [[H | _] | _] -> true
  H [_ | Os] -> (g2s.head-in? H Os))
(define g2s.dml-opts-ok?
  _ [] -> true
  K [O | Os] -> (and (g2s.dml-opt-ok? K O) (and (not (g2s.head-in? (head O) Os)) (g2s.dml-opts-ok? K Os))))
(define g2s.dml Env S -> (let Pr (g2s.dml-parse S)
                           (if (and (cons? Pr) (g2s.dml-opts-ok? (head (head (tail Pr))) (head (tail (tail (tail (tail Pr)))))))
                               (g2s.dml-1 Env Pr)
                               S)))
(define g2s.dml-1 Env [X [K | Tt] P As Opt] ->
  (let T (head (reverse Tt))
       DEnv (g2s.dml-env Env T)
       Touch (let Tc (g2s.opt touch Opt) (if (= Tc []) [] (g2s.ivals DEnv (tail Tc))))
       W (append [K | Tt] (append [g2s.pre [where (g2s.expr DEnv P)]]
                                  (if (= K update) [[assign | (g2s.ivals DEnv As)] [touch | Touch]]
                                      (if (= K soft-delete) [[touch | Touch]] []))))
       On (g2s.opt on Opt)
    (if (= On [])
        [dml X W]
        (let C (head (tail (head (tail On))))
          [dml X W [on C | (g2s.stmts Env (tail (tail On)))]]))))

\\ body binders, collected over the whole op body (over-approximate: a name bound anywhere in the
\\ body is in scope for DML name resolution, so a column of the same name is ambiguous: a REJECT,
\\ never a silent pre-row read). Each enters the op's statement Env as [N | N], a no-op for every other lookup.
\\ The (on (sql-err S) ARM) binder S of an insert or DML on-arm is one of them (KX twins upd-errshadow-*,
\\ mutant KX-12).
(define g2s.binders
  [let X | _] -> [X] where (symbol? X)
  [S | Ss] -> (g2s.binders-syntax S Ss) where (= (g2s.kind S) syntax)
  [H X | Rest] -> [X | (g2s.binders-l Rest)] where (and (symbol? X) (element? H [let-port read-one read-page decode-vocab lock insert update-present update-dirty soft-delete delete collect-errors]))
  [default V _] -> [V] where (symbol? V)
  [on [sql-err C] | Arm] -> [C | (g2s.binders-l Arm)] where (symbol? C)
  [X | Y] -> (append (g2s.binders X) (g2s.binders-l Y))
  _ -> [])
(define g2s.binders-l [X | Y] -> (append (g2s.binders X) (g2s.binders-l Y))
  _ -> [])
(define g2s.binders-syntax S Ss -> (let T (get S g2s.syntax) (g2s.binders (g2s.subst (g2s.zip (head T) Ss) (head (tail T))))))
(define g2s.binder-env Env Ss -> (append Env (map (/. N [N | N]) (g2s.binders-l Ss))))
(define g2s.check
  Env [check F | Ss] -> [check F | (g2s.stmts Env Ss)]
  Env [then | Ss] -> [then | (g2s.stmts Env Ss)]
  Env X -> X)

\\ ---- signatures
(define g2s.arrows [] R -> [R]
  [T | Ts] R -> [T --> | (g2s.arrows Ts R)])
(define g2s.sig Ts R -> (append [{] (append (if (= Ts []) [-->] []) (append (g2s.arrows Ts R) [}]))))
(define g2s.exprt T -> [expr T nn])

\\ query aliases: (from T A) -> (row T); the right side of a left-join -> (row-nl T)
(define g2s.aliases
  [left-join R1 [from T A] P] -> (append (g2s.aliases R1) [[A [row-nl T]] [[on A] [row T]]])
  [from T A] -> [[A [row T]]]
  [X | Y] -> (append (g2s.aliases X) (g2s.aliases Y))
  _ -> [])

(define g2s.param-type T -> [row T] where (= (g2s.kind T) table)
  T -> [expr T nn])

(define g2s.def Name Types R Vars Term ->
  [define Name | (append (g2s.sig Types R) (append Vars [-> (g2s.cx Term)]))])

(define g2s.name P N -> (intern (cn P (str N))))

\\ ---- top-level forms
\\ k.fits? needs literal bounds; a type with none (or beyond the lint bound) is UNKNOWN, not green (G2S-R1)
(define g2s.range-of T -> (let B (trap-error (get T g2s.range) (/. E unknown))
                            (if (cons? B) B (simple-error (cn "g2s.unknown-guard: " (str T))))))

(define g2s.defn Name [{ | Rest] -> [define Name { | (g2s.defn-body Rest)])
(define g2s.defn-body
  [] -> []
  [[k.fits? X T] | Rest] -> (let B (g2s.range-of T) [[k.in? (g2s.defn-body-1 X) (head B) (head (tail B))] | (g2s.defn-body Rest)])
  [X | Rest] -> [(g2s.defn-body-1 X) | (g2s.defn-body Rest)])
(define g2s.defn-op add -> k.add  sub -> k.sub  eq -> k.eq  ne -> k.ne  le -> k.le  lt -> k.lt
  ge -> k.ge  gt -> k.gt  min2 -> k.min2  max2 -> k.max2  some-is -> k.some-is  X -> X)
(define g2s.defn-body-1
  [k.fits? X T] -> (let B (g2s.range-of T) [k.in? (g2s.defn-body-1 X) (head B) (head (tail B))])
  [F | As] -> [(g2s.defn-op F) | (map (/. A (g2s.defn-body-1 A)) As)] where (symbol? F)
  [F | As] -> [(g2s.defn-body-1 F) | (map (/. A (g2s.defn-body-1 A)) As)]
  X -> X)

(define k.some-is [some X] V -> (= X V)
  _ _ -> false)
(declare k.some-is [[option A] --> [A --> boolean]])

(define g2s.formatter [Name Params R Body | _] ->
  (let Env (map (/. P [(head P) | (g2s.var (head P))]) Params)
    (g2s.def (g2s.name "g2s.fmt." Name) (map (/. P (g2s.exprt (head (tail P)))) Params) (g2s.exprt R)
             (map (/. E (tail E)) Env) (g2s.expr Env Body))))

(define g2s.qfn [Name Params Body] ->
  (let Env (map (/. P [(head P) | (g2s.var (head P))]) Params)
    (g2s.def (g2s.name "g2s.qfn." Name) (map (/. P (g2s.param-type (head (tail P)))) Params) [pred nl]
             (map (/. E (tail E)) Env) (g2s.expr Env Body))))

(define g2s.query [Name | Fs] ->
  (let Body (head (g2s.field body Fs))
       Ps (g2s.field params Fs)
       Db (head (g2s.field db Fs))
       As (g2s.aliases Body)
       Env (append (map (/. A [(head A) | (g2s.alias-var (head A))]) As) (map (/. P [(head P) | (g2s.var (head P))]) Ps))
    (g2s.def (g2s.name "g2s.q." Name)
             (append (map (/. A (head (tail A))) As) (map (/. P (g2s.exprt (head (tail P)))) Ps))
             (if (g2s.page-result? (g2s.field result Fs)) [keyset-rel Db] [rel Db])
             (map (/. E (tail E)) Env)
             (if (g2s.dups? (map (/. P (head P)) Ps)) [g2s.q.dup-param] (g2s.expr Env Body)))))

\\ a query with (result (page ...)) is a page query: its body must be a keyset (G2S-03c)
(define g2s.page-result? [[page | _] | _] -> true
  _ -> false)

(define g2s.dry? [] -> false
  [[dry-run | _] | _] -> true
  [_ | Ps] -> (g2s.dry? Ps))

(define g2s.op [Name | Fs] ->
  (let Ins (g2s.field input Fs)
       Env (map (/. I [(head I) | (g2s.var (head I))]) Ins)
       Ts (map (/. I (g2s.exprt (head (tail I)))) Ins)
       Vs (map (/. E (tail E)) Env)
       Term (g2s.stmts (g2s.binder-env Env (g2s.field body Fs)) (g2s.field body Fs))
       Dry (g2s.dry? (g2s.field pipeline Fs))
       Store (put Name g2s.op [Env Ts Vs Term])
    [package null []
      (g2s.def (g2s.name "g2s.op." Name) Ts [stmts out done] Vs Term)
      | (if Dry [(g2s.def (g2s.name "g2s.dry." Name) Ts [stmts [in [s dz]] done] Vs Term)] [])]))

\\ claims are typed where the op responds: (hook C) goes before every respond
(define g2s.hook C [] -> []
  C [[respond | R] | Ss] -> [[hook C] [respond | R] | (g2s.hook C Ss)]
  C [S | Ss] -> [(g2s.hook C S) | (g2s.hook C Ss)] where (cons? S)
  C [S | Ss] -> [S | (g2s.hook C Ss)]
  _ X -> X)

(define g2s.witnesses [[counterexample | Ws]] -> (map (/. W (head (tail (tail W)))) Ws)
  _ -> [])

(define g2s.invariant [Name | Fs] ->
  (let About (head (g2s.field about Fs))
       Shape (head (g2s.field shape Fs))
       Op (if (and (cons? About) (= (head About) op)) (head (tail About)) [])
       Info (if (and (symbol? Op) (element? Shape [step inductive])) (trap-error (get Op g2s.op) (/. E [])) [])
    (if (= Info []) skip
      (let Env (head Info)
           Ps (append (g2s.field assume Fs) (append (g2s.field claim Fs) (g2s.witnesses (g2s.field expect Fs))))
           C (g2s.expr Env [and | Ps])
        (g2s.def (g2s.name "g2s.inv." Name) (head (tail Info)) [stmts out done] (head (tail (tail Info)))
                 (g2s.hook C (head (tail (tail (tail Info))))))))))

(define g2s.declaration? H -> (element? H [spec-module type wire-format codec-rule config database session table
                                           tenant-param legacy port envelope http-error sql-errors env-outcome
                                           lock-decl machine lemma legacy-hole deviation legacy-snapshot asis-equiv
                                           fixture scenario]))

(defmacro g2s-forms-macro
  [defn Name | Rest] -> (do (put Name g2s.kind defn) (g2s.defn Name Rest)) where (g2s.on?)
  [formatter Name | Rest] -> (do (put Name g2s.kind formatter) (g2s.formatter [Name | Rest])) where (g2s.on?)
  [qfn Name | Rest] -> (do (put Name g2s.kind qfn) (g2s.qfn [Name | Rest])) where (g2s.on?)
  [query Name | Rest] -> (do (put Name g2s.kind query) (g2s.query [Name | Rest])) where (and (g2s.on?) (cons? (g2s.field body Rest)))
  [op Name | Rest] -> (g2s.op [Name | Rest]) where (and (g2s.on?) (cons? (g2s.field body Rest)))
  [syntax [Name | Ps] Body] -> (do (put Name g2s.kind syntax) (put Name g2s.syntax [Ps Body]) skip) where (g2s.on?)
  [invariant Name | Rest] -> (g2s.invariant [Name | Rest]) where (g2s.on?)
  [H Name F | _] -> skip where (and (g2s.on?) (g2s.declaration? H)))
