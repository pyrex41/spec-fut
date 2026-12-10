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
\\                 (in (s dz)) when the pipeline has (dry-run ... (outer-tx))
\\   invariant  -> the op's term with (hook claim) before every respond (shapes step, inductive)
\\   syntax     -> stored; uses are substituted (pure template substitution, K5)
\\ G2S-03c: update-present/update-dirty/soft-delete/delete -> [dml X W ...] (g2s.dml), read-page,
\\ respond always with a headers slot, and a query with (result (page ...)) typed at (keyset-rel Db).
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
  Env [select R | Fs] -> [select (g2s.expr Env R) | (map (/. F [(head F) (g2s.expr Env (head (tail F)))]) Fs)]
  Env [aggs | Fs] -> [aggs | (map (/. F [(head F) (g2s.expr Env (head (tail F)))]) Fs)]
  Env [forall-row R T S P] -> [forall-row R T S (g2s.expr Env P)]
  Env [exists-row R T S P] -> [exists-row R T S (g2s.expr Env P)]
  Env [F | As] -> [call [fsig F] | (map (g2s.expr Env) As)] where (element? (g2s.kind F) [defn formatter])
  Env [F | As] -> [qfn-call F | (map (g2s.expr Env) As)] where (= (g2s.kind F) qfn)
  Env [F | As] -> [F | (map (g2s.expr Env) As)] where (symbol? F)
  Env S -> (g2s.sym Env S) where (symbol? S)
  Env X -> X)

(define g2s.sym Env S ->
  (let V (g2s.assoc S Env)
       D (g2s.split-dot S)
    (if (not (= V [])) V
      (if (cons? D) [dot (g2s.sym Env (head D)) (head (tail D))] S))))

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
  Env [respond S B | Rest] -> [[respond (g2s.expr Env S) (g2s.expr Env B) [headers | (g2s.headers Env Rest)]]]
  Env [update-present X T [where P] [assign | As] | Opt] -> [(g2s.dml Env X [update update-present T] P As Opt)]
  Env [update-dirty X T [where P] [assign | As] | Opt] -> [(g2s.dml Env X [update update-dirty T] P As Opt)]
  Env [soft-delete X T [where P] | Opt] -> [(g2s.dml Env X [soft-delete T] P [] Opt)]
  Env [delete X T [where P] | Opt] -> [(g2s.dml Env X [delete T] P [] Opt)]
  Env [swallow [as Tag] [catches C] | Rest] ->
    [[swallow [as Tag] [catches C]
              [defaults | (map (/. D [default (head (tail D)) (g2s.expr Env (head (tail (tail D))))]) (g2s.defaults Rest))]
              (g2s.stmts Env (g2s.after-defaults Rest))]]
  Env [collect-errors V | Cs] -> [[collect-errors V (map (g2s.check Env) Cs)]]
  Env S -> [S])

(define g2s.ivals Env Vs -> (map (/. V [(head V) (g2s.expr Env (head (tail V)))]) Vs))

\\ respond: the (headers (NAME E) ...) clause, its values read as expressions; other clauses
\\ (serialize) are codec-only and are not part of the term
(define g2s.headers
  _ [] -> []
  Env [[headers | Hs] | _] -> (g2s.ivals Env Hs)
  Env [_ | Rest] -> (g2s.headers Env Rest))

\\ DML writes other than insert (G2S-03c; DECIDE ruling 2026-12-10). The pre-row is the symbol
\\ g2s.pre (typed (row T) by the g2s-dml rules); in where/assign/touch a bare column name of T reads
\\ it. SQL scoping: the target table is the innermost scope, so a column shadows an op input or a
\\ let name of the same spelling, which is reached through a let alias ((let pid project_id) ...
\\ (where (= project_id pid))); KX twin upd-shadow-*. Column lists come from the props file
\\ ((put T g2s.columns [...]), compiler/lang/g2s-decl.rkt).
(define g2s.opt
  _ [] -> []
  K [[K | V] | _] -> [K | V]
  K [_ | Os] -> (g2s.opt K Os))
(define g2s.col-env T Env ->
  (append (map (/. C [C dot g2s.pre C]) (trap-error (get T g2s.columns) (/. E []))) Env))
(define g2s.dml Env X [K | Tt] P As Opt ->
  (let T (head (reverse Tt))
       CEnv (g2s.col-env T Env)
       Touch (let Tc (g2s.opt touch Opt) (if (= Tc []) [] (g2s.ivals CEnv (tail Tc))))
       W (append [K | Tt] (append [g2s.pre [where (g2s.expr CEnv P)]]
                                  (if (= K update) [[assign | (g2s.ivals CEnv As)] [touch | Touch]]
                                      (if (= K soft-delete) [[touch | Touch]] []))))
       On (g2s.opt on Opt)
    (if (= On [])
        [dml X W]
        (let C (head (tail (head (tail On))))
          [dml X W [on C | (g2s.stmts Env (tail (tail On)))]]))))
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
  [left-join R1 [from T A] P] -> (append (g2s.aliases R1) [[A [row-nl T]]])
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
       Env (append (map (/. A [(head A) | (g2s.var (head A))]) As) (map (/. P [(head P) | (g2s.var (head P))]) Ps))
    (g2s.def (g2s.name "g2s.q." Name)
             (append (map (/. A (head (tail A))) As) (map (/. P (g2s.exprt (head (tail P)))) Ps))
             (if (g2s.page-result? (g2s.field result Fs)) [keyset-rel Db] [rel Db])
             (map (/. E (tail E)) Env) (g2s.expr Env Body))))

\\ a query with (result (page ...)) is a page query: its body must be a keyset (G2S-03c)
(define g2s.page-result? [[page | _] | _] -> true
  _ -> false)

(define g2s.dry? [] -> false
  [[dry-run | Opts] | _] -> (element? [outer-tx] Opts)
  [_ | Ps] -> (g2s.dry? Ps))

(define g2s.op [Name | Fs] ->
  (let Ins (g2s.field input Fs)
       Env (map (/. I [(head I) | (g2s.var (head I))]) Ins)
       Ts (map (/. I (g2s.exprt (head (tail I)))) Ins)
       Vs (map (/. E (tail E)) Env)
       Term (g2s.stmts Env (g2s.field body Fs))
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
