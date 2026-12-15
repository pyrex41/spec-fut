\\ sir-eval, queries and DML (G2S-06′a, G2S-06′b; G2-DAG-PG rows G2S-06′a/b; G2S-DESIGN §0.2; INTEGRATION §6.2 L2).
\\ tcb-report class: checked (a test oracle; no Shen result raises a status). Differential: L2,
\\ compiler/lang/g2s-kx.rkt --suite l2 (q-interp Q-conc on the q-oracle DB and the NULL, strict,
\\ contains, lock and transaction corpora, and (G2S-06′b) the pagination and aggregate corpora,
\\ through compiler/lang/l2-diff.rkt). Mutants:
\\ checks/mutants/SM-3.patch (Kleene: U or F read as F), SM-4.patch (the identity counter rolled
\\ back with the transaction), SM-5.patch (contains(NULL, p) read as F), and the reverse QM-00
\\ (q-interp's Kleene AND as OR, caught here), SM-K1.patch (the keyset NULL-tail step flipped).
\\
\\ Input: the S-IR of a module, the datums sir.shen builds (machine.shen's sir.module-forms), and
\\ the corpus data the harness writes as Shen code (l2.* globals, below). Never printed S-IR read back.
\\ Meaning (the Q-conc reading of q-interp.rkt, which is the definition):
\\   values    int64 (int64.shen), null, true/false, text [t Cps Keys], decimal [dec N S] (N/10^S),
\\             the statement clock [clock I]. Keys are the codec keys (DECIDE OPEN 9, G2S-DESIGN
\\             §2.5): per collation C, [C W1 ... Wn], q-coll's key_c of the value in its fixed-width
\\             units, precomputed by the harness; no table is read here
\\   key_c     at a collated type (text C): the codec key under C (q-coll's key_c, which already
\\             drops the trailing U+0020 under PAD); at any other type the value (text by code points)
\\   3VL       tt / ff / uu. A comparison with a NULL side is uu; and/or are Kleene, n-ary, and stop
\\             at the first ff (and) / tt (or); in is the Kleene or of = over the members at the left
\\             operand's type; WHERE and ON keep tt only; is-null / not-null are total
\\   contains  some window of the subject's key units equals the pattern's key units. LIKE never pads;
\\             the trimmed key gives the same answer because the pattern holds no U+0020 (LR-09, the
\\             argument G2-26′'s PG lowering rests on); a pattern with U+0020 or % _ \\ is an error
\\   compare-type  an explicit collate decides, else a collated side, else the left type
\\   distinct  first occurrence by key_c over the tuple (NULL = NULL), shown as the class
\\             representative: in each collated column the code point least value of the class
\\   left-join every ON-true pair, then each left row with no ON-true right row, NULL-extended
\\   group     keyless: one row; keyed: one row per key_c class of the keys (NULL = NULL), the
\\             keys shown as the class representative; count counts rows, count-col / sum / min /
\\             max read the non-NULL values (sum, min, max NULL when there is none)
\\   le_c      a collated text by pad-compare over its codec key (the pad unit from the harness),
\\             an enum by declaration index
\\   order     ascending keys only (no direction row, NG-3), NULL first unless (nulls-high E);
\\             a stable merge sort over each row's key tuple
\\   keyset    the cursor is the decoded one, [cursor after|before V ...] (one value per key; the
\\             codec is Racket-only), or none for the first page; the rows strictly after it in the
\\             scan order (the order, reversed for before), then those of rank < limit + probe
\\   DML       insert / update-present / update-dirty, set-valued SqlErr over every row and column
\\             (q-interp dml-coerce, dup-key, fk-missing); a failed statement writes nothing; an
\\             insert draws one identity value per row on every attempt, kept on failure and on
\\             rollback (G2-39′); affected = changed rows; update-dirty leaves a row whose assigned
\\             stored values are unchanged, touch included
\\   tx        statements run in order; one inside (swallow (as X) (catches sql) S) continues past
\\             its SqlErr, one with (on (sql-err E) (fail ...)) ends the op and rolls back (counters
\\             kept); savepoint / release / rollback-to nest (rollback-to keeps the counters)
\\   lock      a value: 1 when this session holds the key or no other session does, else 0 (busy
\\             is never SqlErr and aborts nothing); held to the end of the outermost transaction;
\\             the key is (template id, parameter), the parameter inside the template's range
\\ Every evaluation here is deterministic and terminates by construction: dedupe, in, window, the
\\ key checks, the keyset filter and the cut are single passes over finite lists; grouping is one
\\ scan per new key; the merge sort recurses on strictly shorter halves (q.front / q.back). The DSL
\\ has no recursive relation, so there is no fixpoint to saturate. Anything q-interp refuses,
\\ and every form with no L2 meaning, is an error, never a guess.
\\ Loaded with (tc -) after int64.shen, printer.shen, forms.shen, sir.shen and machine.shen.
\\
\\   (g2s.sir-begin) -l MODULE -l DATA (q.l2-run "OUT")   -> prints "L2 cases=N inferences=I"

(define q.err S X -> (simple-error (cn "g2s.sir-eval: " (cn S (cn " " (g2s.print-sir X))))))
(define q.refuse S X -> (simple-error (cn "l2.refuse: " (cn S (cn " " (g2s.print-sir X))))))

\\ ---- corpus data (the harness's data file sets these)
(set l2.schema [])
(set l2.pads [])
(set l2.db [])
(set l2.counters [])
(set l2.templates [])
(set l2.cases [])
(set l2.dschema [])
(set l2.db0 [[] []])
(set dx.cases [])

\\ ---- small list helpers (no kernel higher-order library assumed)
(define q.assq
  K [] -> (q.err "no entry for" K)
  K [[K | V] | _] -> V
  K [_ | Xs] -> (q.assq K Xs))
(define q.assq-or
  _ [] D -> D
  K [[K | V] | _] _ -> V
  K [_ | Xs] D -> (q.assq-or K Xs D))
(define q.set-assq
  K V [] -> [[K | V]]
  K V [[K | _] | Xs] -> [[K | V] | Xs]
  K V [X | Xs] -> [X | (q.set-assq K V Xs)])
(define q.index
  _ [] _ -> -1
  X [X | _] I -> I
  X [_ | Ys] I -> (q.index X Ys (+ I 1)))
(define q.zip3
  [] [] [] -> []
  [S | Ss] [V | Vs] [T | Ts] -> [[S V T] | (q.zip3 Ss Vs Ts)])
(define q.join-str
  _ [] -> ""
  _ [X] -> X
  Sep [X | Xs] -> (cn X (cn Sep (q.join-str Sep Xs))))

\\ ---- 3VL
(define q.not tt -> ff  ff -> tt  uu -> uu)
(define q.k3
  true -> tt
  false -> ff
  null -> uu
  X -> (q.err "not a boolean" X))
(define q.k3b true -> tt  false -> ff)

\\ ---- key_c, le_c, contains_c
(define q.weights
  C [] -> (q.err "no codec key under" C)
  C [[C | W] | _] -> W
  C [_ | Ks] -> (q.weights C Ks))
(define q.key
  C [t _ Ks] -> (q.weights C Ks)
  C X -> (q.err "a collation key of a non-text value" X))

(define q.key=
  [text C] A B -> (= (q.key C A) (q.key C B))
  _ A B -> (q.veq A B))
\\ equality and order at an uncollated type, dispatched on the left value, then on the right one;
\\ a decimal against an int scales the int
(define q.veq
  [dec N S] B -> (= N (q.dec-of B S))
  [t X _] B -> (= X (q.cps-of B))
  A B -> (q.veq-r B A))
(define q.veq-r
  [dec N S] A -> (= (q.dec-of A S) N)
  B A -> (= A B))
(define q.dec-of
  [dec N S] S -> N
  B S -> (q.scale B S) where (q.int? B)
  B _ -> (q.err "a decimal compared with" B))
(define q.cps-of
  [t X _] -> X
  B -> (q.err "text compared with" B))
(define q.int?
  [k.i64 _ _] -> true
  X -> (integer? X))
(define q.scale N 0 -> N
  N S -> (* 10 (q.scale N (- S 1))))

\\ le_c: a collated text by q-coll's pad-compare over the codec keys (G2S-06′b), an enum by its
\\ declaration index, int by int64 order, decimal by value, other text by code points
(define q.le
  [text C] A B -> (q.coll-le (q.key C A) (q.key C B) (q.pad C))
  [enum | Ls] A B -> (<= (q.label-index A Ls) (q.label-index B Ls))
  _ A B -> (q.le-v A B))
\\ pad-compare (q-coll coll-compare): unit by unit; when one side runs out, under PAD it goes on as
\\ the pad unit P (the weight of U+0020; the keys are trimmed, which pad-compare cannot tell from
\\ untrimmed), under NO PAD (P = none) a proper prefix sorts first
(define q.coll-le
  [] Ys P -> (q.pad-le-r Ys P)
  [X | Xs] [] P -> (q.pad-le-l [X | Xs] P)
  [X | Xs] [X | Ys] P -> (q.coll-le Xs Ys P)
  [X | _] [Y | _] _ -> (< X Y))
\\ the left side ran out: pad <= the rest of the right side
(define q.pad-le-r
  [] _ -> true
  _ none -> true
  [Y | Ys] P -> (if (= Y P) (q.pad-le-r Ys P) (< P Y)))
\\ the right side ran out: the rest of the left side <= pad
(define q.pad-le-l
  [] _ -> true
  _ none -> false
  [X | Xs] P -> (if (= X P) (q.pad-le-l Xs P) (< X P)))
(define q.pad C -> (q.assq C (value l2.pads)))
(define q.label-index [t Cps _] Ls -> (q.index Cps Ls 0))
(define q.le-v
  [t X _] B -> (q.cp-le X (q.cps-of B))
  [dec N S] B -> (<= N (q.dec-of B S))
  true B -> (= B true)
  false _ -> true
  A B -> (q.le-r B A))
(define q.le-r
  [dec N S] A -> (<= (q.dec-of A S) N)
  B A -> (k.le A B))
(define q.cp-le
  [] _ -> true
  [_ | _] [] -> false
  [X | Xs] [X | Ys] -> (q.cp-le Xs Ys)
  [X | _] [Y | _] -> (< X Y))

(define q.contains
  [text C] [t _ Ks] [t Cps Ps] -> (q.window (q.weights C Ks) (q.weights C Ps)) where (q.like-plain? Cps)
  [text C] _ P -> (q.err "contains: a pattern with U+0020 or a LIKE metacharacter is not modelled (LR-09)" P)
  T X P -> (q.err "contains at a type without a collation" T))
(define q.like-plain?
  [] -> true
  [C | Cs] -> (and (not (element? C [32 37 92 95])) (q.like-plain? Cs)))
(define q.window
  X P -> true where (q.prefix? P X)
  [] _ -> false
  [_ | Xs] P -> (q.window Xs P))
(define q.prefix?
  [] _ -> true
  [P | Ps] [P | Xs] -> (q.prefix? Ps Xs)
  _ _ -> false)

\\ ---- expressions: (@p value type)
(define q.ev
  N _ -> (@p N int) where (integer? N)
  [i64 S] _ -> (@p (k.i64-of-string S) int)
  true _ -> (@p true bool)
  false _ -> (@p false bool)
  [ctor none] _ -> (@p null null)
  [ctor some X] Env -> (q.ev X Env)
  [collate E C] Env -> (@p (fst (q.ev E Env)) [text C])
  [enum T C] _ -> (@p (q.enum-code T C) int)
  [col C] Env -> (q.look [col C] Env)
  [arg X] Env -> (q.look X Env)
  S _ -> (@p [t (tail (g2s.text-cps S)) []] text) where (string? S)
  X Env -> (q.look-name X Env) where (symbol? X)
  X _ -> (q.err "no L2 meaning for" X))
(define q.look
  X [] -> (q.err "unbound name" X)
  X [[X V T] | _] -> (@p V T)
  X [_ | Env] -> (q.look X Env))
\\ a bare name: a DML row's column [col X] when there is one (dsl-read and the Shen typing reject a
\\ name that is both a column and in scope, G2S-LANGUAGE §5A), else the binding X
(define q.look-name X Env -> (q.look-col (q.entry [col X] Env) X Env))
(define q.look-col
  [] X Env -> (q.look X Env)
  [_ V T] _ _ -> (@p V T))
(define q.entry
  _ [] -> []
  K [[K | R] | _] -> [K | R]
  K [_ | Es] -> (q.entry K Es))

\\ ---- predicates -> tt | ff | uu
(define q.pr
  [and | Ps] Env -> (q.and Ps Env tt)
  [or | Ps] Env -> (q.or Ps Env ff)
  [not P] Env -> (q.not (q.pr P Env))
  [is-null A] Env -> (if (= (fst (q.ev A Env)) null) tt ff)
  [not-null A] Env -> (if (= (fst (q.ev A Env)) null) ff tt)
  [in A | Ms] Env -> (let X (q.ev A Env) (q.in Ms (fst X) (snd X) Env ff))
  [= A B] Env -> (q.cmp eq A B Env)
  [[vector 0] A B] Env -> (q.cmp ne A B Env)                   \\ <> (the 43.7 reader reads <> as (vector 0))
  [< A B] Env -> (q.cmp lt A B Env)
  [<= A B] Env -> (q.cmp le A B Env)
  [> A B] Env -> (q.cmp gt A B Env)
  [>= A B] Env -> (q.cmp ge A B Env)
  [contains A B] Env -> (q.cmp contains A B Env)
  [F | As] Env -> (q.qfn-call F As Env) where (q.qfn? F)
  E Env -> (q.k3 (fst (q.ev E Env))))
(define q.and
  [] _ Acc -> Acc
  [P | Ps] Env Acc -> (let V (q.pr P Env) (if (= V ff) ff (q.and Ps Env (if (= V uu) uu Acc)))))
(define q.or
  [] _ Acc -> Acc
  [P | Ps] Env Acc -> (let V (q.pr P Env) (if (= V tt) tt (q.or Ps Env (if (= V uu) uu Acc)))))
\\ the Kleene or of X = M over the members, at the left operand's type
(define q.in
  [] _ _ _ Acc -> Acc
  [M | Ms] X T Env Acc -> (let V (q.cmp-v eq X (fst (q.ev M Env)) T)
                            (if (= V tt) tt (q.in Ms X T Env (if (= V uu) uu Acc)))))
(define q.cmp Op A B Env ->
  (let X (q.ev A Env)
       Y (q.ev B Env)
    (q.cmp-v Op (fst X) (fst Y) (q.ctype A (snd X) B (snd Y)))))
\\ compare-type, one operand at a time: an explicit collate on A, then on B, then a collated type
\\ of A, then of B, else A's type
(define q.ctype
  [collate | _] Ta _ _ -> Ta
  _ Ta B Tb -> (q.ctype-b B Tb Ta))
(define q.ctype-b
  [collate | _] Tb _ -> Tb
  _ Tb Ta -> (q.ctype-c Ta Tb))
(define q.ctype-c
  [text C] _ -> [text C]
  Ta Tb -> (q.ctype-d Tb Ta))
(define q.ctype-d
  [text C] _ -> [text C]
  _ Ta -> Ta)
\\ a comparison with a NULL side is U
(define q.cmp-v Op A B T -> (q.cmp-n (or (= A null) (= B null)) Op A B T))
(define q.cmp-n
  true _ _ _ _ -> uu
  false Op A B T -> (q.cmp-op Op A B T))
(define q.cmp-op
  eq A B T -> (q.k3b (q.key= T A B))
  ne A B T -> (q.not (q.k3b (q.key= T A B)))
  lt A B T -> (q.not (q.k3b (q.le T B A)))
  le A B T -> (q.k3b (q.le T A B))
  gt A B T -> (q.not (q.k3b (q.le T A B)))
  ge A B T -> (q.k3b (q.le T B A))
  contains A B T -> (q.k3b (q.contains T A B)))

\\ ---- relations: a list of rows, each row a list of [Name Value Type] in column order
\\ a table's columns [[C Type] ...]: the corpus schema's, else the module's (table T ... (columns
\\ (C TYPE null|not-null) ...)), each type resolved through the module's type forms
(define q.cols T -> (q.cols-of (q.assq-or T (value l2.schema) none) T))
(define q.cols-of
  none T -> (map (/. Cd [(head Cd) (q.dsl-type (head (tail Cd)))]) (tail (sir.one columns (q.find table T (value q.forms)) fail)))
  Cols _ -> Cols)
(define q.table?
  T -> true where (cons? (q.assq-or T (value l2.schema) []))
  T -> (cons? (q.entry T (map (function tail) (sir.heads table (value q.forms))))))
\\ a declared type's comparison type: int (int types, newtypes of them, int-stored enums), bool,
\\ text (text C) by its collation, date/datetime/timestamp as text
(define q.dsl-type
  int -> int
  text -> text
  bool -> bool
  boolean -> bool
  i64 -> int
  [int | _] -> int
  [bool | _] -> bool
  [newtype T] -> (q.dsl-type T)
  [option T] -> (q.dsl-type T)
  [text _ _ Coll | _] -> [text Coll]
  [enum [storage int] | _] -> int
  [cursor | _] -> cursor
  [date] -> text
  [datetime | _] -> text
  [timestamp | _] -> text
  T -> (q.dsl-type (q.type-def T)) where (symbol? T)
  T -> (q.err "a type with no L2 meaning" T))
(define q.type-def T -> (head (q.find type T (value q.forms))))
\\ (enum T c): c's code in T's int-stored enum
(define q.enum-code T C -> (q.enum-case C (q.type-def T)))
(define q.enum-case
  C [enum [storage int] [cases | Cs]] -> (head (tail (q.entry C Cs)))
  C D -> (q.err "an enum literal of a type with no int storage" D))

\\ a qfn call (qfn F ((P T) ...) BODY): the body under its parameters; a row parameter (T a table)
\\ takes the caller's alias A, so P.c reads A.c
(define q.qfn? F -> (cons? (q.entry F (value q.qfns))))
(define q.qfn-call F As Env ->
  (let D (q.entry F (value q.qfns))
    (q.pr (head (tail (tail D))) (q.qfn-env (head (tail D)) As Env))))
(define q.qfn-env
  [] [] _ -> []
  [[P T] | Ps] [A | As] Env -> (append (q.qfn-arg (q.table? T) P A Env) (q.qfn-env Ps As Env))
  Ps As _ -> (q.err "a qfn call's arity" As))
(define q.qfn-arg
  true P A Env -> (q.realias (explode (cn (str A) ".")) (str P) Env)
  false P A Env -> (let X (q.ev A Env) [[P (fst X) (snd X)]]))
(define q.realias
  _ _ [] -> []
  Pre P [[S V T] | Es] -> (q.realias-1 (q.unprefix Pre (explode (str S))) P V T (q.realias Pre P Es)) where (symbol? S)
  Pre P [_ | Es] -> (q.realias Pre P Es))
(define q.realias-1
  fail _ _ _ Rest -> Rest
  Cs P V T Rest -> [[(intern (cn P (cn "." (q.implode Cs)))) V T] | Rest])
(define q.unprefix
  [] Cs -> Cs
  [C | Ps] [C | Cs] -> (q.unprefix Ps Cs)
  _ _ -> fail)
(define q.implode
  [] -> ""
  [C | Cs] -> (cn C (q.implode Cs)))
(define q.dot A C -> (intern (cn (str A) (cn "." (str C)))))
(define q.from T A ->
  (let Cols (q.cols T)
       Ss (map (/. Cd (q.dot A (head Cd))) Cols)
       Ts (map (/. Cd (head (tail Cd))) Cols)
    (map (/. Vs (q.zip3 Ss Vs Ts)) (q.assq-or T (value l2.db) []))))
(define q.null-row T A ->
  (map (/. Cd [(q.dot A (head Cd)) null (head (tail Cd))]) (q.cols T)))

(define q.rel
  [from T A] _ -> (q.from T A)
  [where R P] Ps -> (q.where (q.rel R Ps) P Ps)
  [join R1 R2 P] Ps -> (q.join (q.rel R1 Ps) (q.rel R2 Ps) P Ps)
  [left-join R1 [from T A] P] Ps -> (let Ls (q.rel R1 Ps)
                                         Rs (q.from T A)
                                      (append (q.join Ls Rs P Ps) (q.lext Ls Rs P Ps (q.null-row T A))))
  [select R | Fs] Ps -> (map (/. Row (q.select Fs (append Row Ps))) (q.rel R Ps))
  [distinct R] Ps -> (let Rows (q.rel R Ps) (q.dedupe Rows Rows []))
  [group R [keys] [aggs | As]] Ps -> [(q.group As (map (/. Row (append Row Ps)) (q.rel R Ps)))]
  [group R [keys | Ks] [aggs | As]] Ps -> (q.groups Ks As (map (/. Row (append Row Ps)) (q.rel R Ps)))
  [order R | Ks] Ps -> (q.sorted-rows (q.spec Ks) (q.rel R Ps) Ps)
  [keyset R [order | Ks] [cursor C] [limit L] [probe P]] Ps ->
    (q.keyset (q.spec Ks) (fst (q.ev C Ps)) (q.count-of L Ps P) (q.rel R Ps) Ps)
  R _ -> (q.err "no L2 meaning for the relation" R))
(define q.where
  [] _ _ -> []
  [Row | Rows] P Ps -> (if (= (q.pr P (append Row Ps)) tt) [Row | (q.where Rows P Ps)] (q.where Rows P Ps)))
(define q.join
  [] _ _ _ -> []
  [L | Ls] Rs P Ps -> (append (q.join1 L Rs P Ps) (q.join Ls Rs P Ps)))
(define q.join1
  _ [] _ _ -> []
  L [R | Rs] P Ps -> (let Row (append L R)
                       (if (= (q.pr P (append Row Ps)) tt) [Row | (q.join1 L Rs P Ps)] (q.join1 L Rs P Ps))))
\\ the left rows with no ON-true right row, NULL-extended (the search stops at the first match)
(define q.lext
  [] _ _ _ _ -> []
  [L | Ls] Rs P Ps N -> (if (q.matched? Rs L P Ps) (q.lext Ls Rs P Ps N) [(append L N) | (q.lext Ls Rs P Ps N)]))
(define q.matched?
  [] _ _ _ -> false
  [R | Rs] L P Ps -> (or (= (q.pr P (append (append L R) Ps)) tt) (q.matched? Rs L P Ps)))
(define q.select
  [] _ -> []
  [[F E] | Fs] Env -> (let X (q.ev E Env) [[F (fst X) (snd X)] | (q.select Fs Env)]))

\\ distinct: Kept holds the class representatives already shown, newest first
(define q.dedupe
  [] _ Kept -> (reverse Kept)
  [R | Rs] All Kept -> (if (q.any-row= R Kept) (q.dedupe Rs All Kept) (q.dedupe Rs All [(q.rep R All) | Kept])))
(define q.any-row=
  _ [] -> false
  R [K | Ks] -> (or (q.row= R K) (q.any-row= R Ks)))
\\ tuple key_c: NULL equals NULL and nothing else
(define q.row=
  [] [] -> true
  [[_ null _] | As] [[_ null _] | Bs] -> (q.row= As Bs)
  [[_ null _] | _] _ -> false
  _ [[_ null _] | _] -> false
  [[_ A T] | As] [[_ B _] | Bs] -> (and (q.key= T A B) (q.row= As Bs)))
\\ the class representative: per collated column, the code point least value of R's class
(define q.rep R All -> (q.rep-cols R (q.class R All)))
(define q.class
  _ [] -> []
  R [X | Xs] -> (if (q.row= R X) [X | (q.class R Xs)] (q.class R Xs)))
(define q.rep-cols
  [] _ -> []
  [[N V [text C]] | Cs] Cl -> [[N (q.cp-min V (map (/. X (head (tail (head X)))) Cl)) [text C]] | (q.rep-cols Cs (map (function tail) Cl))]
  [C | Cs] Cl -> [C | (q.rep-cols Cs (map (function tail) Cl))])
(define q.cp-min
  V [] -> V
  null _ -> null
  [t X K] [[t Y L] | Vs] -> (if (q.cp-le X Y) (q.cp-min [t X K] Vs) (q.cp-min [t Y L] Vs))
  V [_ | Vs] -> (q.cp-min V Vs))

\\ ---- order and keyset (G2S-06′b; q-interp order-top, G2-24′, L§8.3). A spec is [[E Nf Desc] ...],
\\ one per key, Nf true when NULL sorts first: a bare key and (nulls-low E) ascend with NULL first,
\\ (nulls-high E) ascends with NULL last (no desc row, NG-3: Desc is false). The spec run backwards
\\ (both flags flipped) is the scan order of a backward page. A row is ordered by its key tuple [[V T] ...], V the key's
\\ value and T its type, computed once per row.
(define q.spec
  [] -> []
  [[nulls-low E] | Ks] -> [[E true false] | (q.spec Ks)]
  [[nulls-high E] | Ks] -> [[E false false] | (q.spec Ks)]
  [E | Ks] -> [[E true false] | (q.spec Ks)])
(define q.reverse-spec
  [] -> []
  [[E Nf D] | Ks] -> [[E (not Nf) (not D)] | (q.reverse-spec Ks)])
(define q.keyed Spec Rows Ps -> (map (/. Row [(q.key-tuple Spec (append Row Ps)) | Row]) Rows))
(define q.key-tuple
  [] _ -> []
  [[E _ _] | Sp] Env -> (let X (q.ev E Env) [[(fst X) (snd X)] | (q.key-tuple Sp Env)]))
\\ A strictly before B in Spec (q-interp order-before?): the first key where they differ decides
(define q.before?
  [] _ _ -> false
  [[_ Nf D] | Sp] [[A T] | As] [[B _] | Bs] -> (q.before-k A B T Nf D Sp As Bs))
\\ dispatch on the left value: a NULL is before a value iff NULLs come first, a NULL ties a NULL
(define q.before-k
  null B _ Nf _ Sp As Bs -> (q.before-null B Nf Sp As Bs)
  A null _ Nf _ _ _ _ -> (not Nf)                         \\ the NULL-tail step: a value before NULL iff NULL is last
  A B T _ D Sp As Bs -> (q.before-v (q.lt T A B D) A B T Sp As Bs))
(define q.before-null
  null _ Sp As Bs -> (q.before? Sp As Bs)
  _ Nf _ _ _ -> Nf)
(define q.before-v
  true _ _ _ _ _ _ -> true
  false A B T Sp As Bs -> (and (q.key= T A B) (q.before? Sp As Bs)))
\\ strictly less in the key's direction: not (B <= A) ascending, not (A <= B) descending
(define q.lt
  T A B false -> (not (q.le T B A))
  T A B true -> (not (q.le T A B)))
\\ a stable merge sort of keyed rows [Keys | Row] (a tie keeps the input order, as q-interp's sort)
(define q.msort
  _ [] -> []
  _ [X] -> [X]
  Sp Xs -> (q.merge-k Sp (q.msort Sp (q.front Xs Xs)) (q.msort Sp (q.back Xs Xs))))
\\ the first floor(n/2) elements and the rest (Fast walks two steps per Slow step)
(define q.front
  [_ _ | Fast] [S | Slow] -> [S | (q.front Fast Slow)]
  _ _ -> [])
(define q.back
  [_ _ | Fast] [_ | Slow] -> (q.back Fast Slow)
  _ Slow -> Slow)
(define q.merge-k
  _ [] Ys -> Ys
  _ Xs [] -> Xs
  Sp [X | Xs] [Y | Ys] -> (if (q.before? Sp (head Y) (head X)) [Y | (q.merge-k Sp [X | Xs] Ys)] [X | (q.merge-k Sp Xs [Y | Ys])]))
(define q.sorted-rows Spec Rows Ps -> (map (function tail) (q.msort Spec (q.keyed Spec Rows Ps))))
\\ the cut (q-interp ranked): a row's rank is the number of rows strictly before it, so tied rows
\\ share one; the rows of rank < Cut, in order. The ranks never fall along the sorted list, so the
\\ walk stops at the first rank >= Cut
(define q.cut
  _ [] _ _ _ _ -> []
  Sp [X | Xs] Prev N Rank Cut -> (let R (q.rank Sp Prev X N Rank)
                                   (if (< R Cut) [(tail X) | (q.cut Sp Xs X (+ N 1) R Cut)] [])))
(define q.rank
  _ none _ N _ -> N
  Sp Prev X N Rank -> (if (q.before? Sp (head Prev) (head X)) N Rank))
\\ limit + probe, a count >= 0 (a NULL or negative limit is refused, as q-interp's)
(define q.count-of L Ps P -> (q.count-n (fst (q.ev L Ps)) (fst (q.ev P Ps))))
(define q.count-n
  N P -> (+ N P) where (and (integer? N) (and (integer? P) (>= N 0)))
  N _ -> (q.err "limit is not an int >= 0" N))
\\ keyset: no cursor (none) is the first page; a decoded cursor [cursor after|before V ...] (one value
\\ per key) keeps the rows strictly after it in the scan order (the order for after, the reversed
\\ order for before), then the rows of rank < limit + probe in that scan order: a backward page comes
\\ out nearest the cursor first, probe row last (the page envelope reverses it, G2-34)
(define q.keyset
  Spec null Cut Rows Ps -> (q.cut Spec (q.msort Spec (q.keyed Spec Rows Ps)) none 0 0 Cut)
  Spec [cursor after | Vs] Cut Rows Ps -> (q.keyset-from Spec Vs Cut Rows Ps)
  Spec [cursor before | Vs] Cut Rows Ps -> (q.keyset-from (q.reverse-spec Spec) Vs Cut Rows Ps)
  _ C _ _ _ -> (q.err "not a decoded cursor" C))
(define q.keyset-from Scan Vs Cut Rows Ps ->
  (let Ks (q.keyed Scan Rows Ps)
       Cur (q.cursor-tuple Vs Ks)
    (q.cut Scan (q.msort Scan (q.past Scan Cur Ks)) none 0 0 Cut)))
\\ the cursor's tuple, each value at its key's type (a NULL on a NOT NULL key is refused at decode,
\\ ERR-10: here every key is nullable as far as the evaluator knows)
(define q.cursor-tuple
  Vs [] -> (map (/. V [V int]) Vs)
  Vs [[Ks | _] | _] -> (q.cursor-at Vs Ks))
(define q.cursor-at
  [] [] -> []
  [V | Vs] [[_ T] | Ks] -> [[V T] | (q.cursor-at Vs Ks)]
  Vs _ -> (q.err "a cursor's arity" Vs))
(define q.past
  _ _ [] -> []
  Sp Cur [X | Xs] -> (if (q.before? Sp Cur (head X)) [X | (q.past Sp Cur Xs)] (q.past Sp Cur Xs)))

\\ ---- groups (G2S-06′b; q-interp group, G2-25′). Keyless: one row, even over no rows. Keyed: one row
\\ per key_c class of the key tuple (NULL = NULL), in first-occurrence order, the key shown as the
\\ class representative (as distinct) and named by its key expression. count counts the rows;
\\ count-col, sum, min and max read the non-NULL values only; sum, min and max are NULL when there
\\ is none
(define q.groups Ks As Envs -> (q.groups-h Ks As (map (/. Env [(q.group-key Ks Env) | Env]) Envs) []))
(define q.group-key
  [] _ -> []
  [K | Ks] Env -> (let X (q.ev K Env) [[K (fst X) (snd X)] | (q.group-key Ks Env)]))
\\ Seen: the key tuples already shown
(define q.groups-h
  _ _ [] _ -> []
  Ks As [[Key | Env] | Rest] Seen ->
    (if (q.any-row= Key Seen)
        (q.groups-h Ks As Rest Seen)
        (let Members (q.members Key [[Key | Env] | Rest])
          [(append (q.rep Key (map (function head) Members)) (q.group As (map (function tail) Members)))
           | (q.groups-h Ks As Rest [Key | Seen])])))
(define q.members
  _ [] -> []
  Key [[K | Env] | Rest] -> (if (q.row= Key K) [[K | Env] | (q.members Key Rest)] (q.members Key Rest)))
(define q.group
  [] _ -> []
  [[F [count]] | As] Envs -> [[F (length Envs) int] | (q.group As Envs)]
  [[F [count-col E]] | As] Envs -> [[F (q.count-col E Envs 0) int] | (q.group As Envs)]
  [[F [sum E]] | As] Envs -> [[F (q.agg sum E Envs null) int] | (q.group As Envs)]
  [[F [Agg E]] | As] Envs -> [[F (q.agg Agg E Envs null) (q.agg-type E Envs)] | (q.group As Envs)] where (element? Agg [max min])
  [A | _] _ -> (q.err "no L2 meaning for the aggregate" A))
(define q.count-col
  _ [] N -> N
  E [Env | Envs] N -> (q.count-col E Envs (if (= (fst (q.ev E Env)) null) N (+ N 1))))
(define q.agg-type
  _ [] -> int
  E [Env | _] -> (snd (q.ev E Env)))
(define q.agg
  _ _ [] Acc -> Acc
  Agg E [Env | Envs] Acc -> (let X (q.ev E Env) (q.agg Agg E Envs (q.agg1 Agg (fst X) Acc (snd X)))))
(define q.agg1
  _ null Acc _ -> Acc
  _ V null _ -> V
  sum V Acc _ -> (k.add Acc V)
  max V Acc T -> (if (q.le T Acc V) V Acc)
  min V Acc T -> (if (q.le T V Acc) V Acc))

\\ ---- a query: [query Name (params (P T) ...) (body R) ...], P bound from the case's [P V] pairs
(define q.find
  K N [] -> (q.err "not in the module" [K N])
  K N [[K N | Fs] | _] -> Fs
  K N [_ | Xs] -> (q.find K N Xs))
\\ the module's forms, types and qfns, read once per corpus
(define q.load-module ->
  (let Fs (set q.forms (sir.module-forms))
    (set q.qfns (map (/. Q (tail Q)) (sir.heads qfn Fs)))))
(set q.forms [])
(set q.qfns [])
(define q.query-rows N Binds ->
  (let Fs (q.find query N (value q.forms))
       Ps (map (/. D (q.param D Binds)) (tail (sir.one params Fs [params])))
       R (head (tail (sir.one body Fs fail)))
    (map (/. Row (map (/. C (head (tail C))) Row)) (q.rel R Ps))))
\\ an order-sensitive query (order or keyset at the top) prints each row with its position
(define q.ordered? N -> (element? (head (head (tail (sir.one body (q.find query N (value q.forms)) fail)))) [order keyset]))
(define q.rows-out
  _ [] _ -> []
  false [Vs | Rows] K -> [(cn "ROW " (q.row-line Vs)) | (q.rows-out false Rows K)]
  true [Vs | Rows] K -> [(cn "ORD " (cn (str K) (cn " " (q.row-line Vs)))) | (q.rows-out true Rows (+ K 1))])
(define q.param [P T] Binds -> [P (head (q.assq P Binds)) (q.ptype T)])
(define q.ptype T -> (q.dsl-type T))

\\ ---- DML (q-interp q-dml under Q-conc). A table: [T Cols Primary Uniques Fks Defaults],
\\ Cols [[C Type Nullable Charset] ...]; the database [Tables Counters]
(define q.dtable T -> [T | (q.assq T (value l2.dschema))])
(define q.tcols [_ Cols | _] -> Cols)
(define q.tprimary [_ _ Pk | _] -> Pk)
(define q.tuniques [_ _ _ Us | _] -> Us)
(define q.tfks [_ _ _ _ Fks | _] -> Fks)
(define q.tdefaults [_ _ _ _ _ Ds] -> Ds)
(define q.cpos Tb C -> (let I (q.index C (map (function head) (q.tcols Tb)) 0)
                         (if (< I 0) (q.refuse "unknown column" C) I)))
(define q.ctype-of Tb C -> (head (tail (nth (+ 1 (q.cpos Tb C)) (q.tcols Tb)))))
(define q.rows [Tables _] T -> (q.assq-or T Tables []))
(define q.counter [_ Cs] T -> (q.assq-or T Cs 0))
(define q.put-rows [Tables Cs] T Rows -> [(q.set-assq T Rows Tables) Cs])
(define q.put-counter [Tables Cs] T N -> [Tables (q.set-assq T N Cs)])
(define q.keep-counters [_ Cs] [Tables _] -> [Tables Cs])

\\ coercion of a written value to its column: [ok V] | [err Class ...]; a refusal is an error
(define q.coerce [C Ty Nullable Cs] V -> (q.coerce-v V Ty Nullable Cs C))
\\ NULL and the clock by the value, everything else by the column type
(define q.coerce-v
  null _ true _ _ -> [ok null]
  null _ false _ _ -> [err not-null]
  [clock I] Ty _ _ C -> (if (element? Ty [[datetime 6] [timestamp 6]]) [ok [clock I]] (q.refuse "db-clock into" [C Ty]))
  V Ty _ Cs C -> (q.coerce-ty Ty V Cs C))
(define q.coerce-ty
  [int B U] V _ C -> (q.coerce-int B U V C)
  [decimal P S U] [t Cps _] _ C -> (q.coerce-dec P S U Cps C)
  [text Kind N] [t Cps _] Cs C -> (q.coerce-text Kind N Cs Cps C)
  [date] [t Cps _] _ C -> (q.coerce-date Cps C)
  [datetime F] [t Cps _] _ C -> (q.coerce-dt false Cps C)
  [timestamp F] [t Cps _] _ C -> (q.coerce-dt true Cps C)
  Ty V _ C -> (q.refuse "a write not modelled" [C Ty V]))
(define q.digit? D -> (and (>= D 48) (<= D 57)))
(define q.no-digit?
  [] -> true
  [D | Ds] -> (and (not (q.digit? D)) (q.no-digit? Ds)))
(define q.all-digits?
  [] -> true
  [D | Ds] -> (and (q.digit? D) (q.all-digits? Ds)))
\\ one pass: all (non-empty, digits only) | none (no digit) | mixed
(define q.digit-class Ds -> (q.dclass Ds true false))
(define q.dclass
  [] true true -> all
  [] _ false -> none
  [] false true -> mixed
  [D | Ds] All Any -> (if (q.digit? D) (q.dclass Ds All true) (q.dclass Ds false Any)))

\\ int family: an int64 value or [+-]digits; a value past int64 is out of range like any other
(define q.coerce-int
  64 true _ C -> (q.refuse "bigint unsigned past int64 is not modelled" C)
  B U [overflow] C -> [err out-of-range]
  B U [t Cps _] C -> (q.coerce-int-s B U Cps C)
  B U V C -> (if (q.in-int? B U V) [ok V] [err out-of-range]) where (q.int? V)
  _ _ V C -> (q.refuse "an int value" [C V]))
(define q.coerce-int-s
  B U [43 D | Ds] C -> (q.coerce-int-d B U 1 [D | Ds] C)
  B U [45 D | Ds] C -> (q.coerce-int-d B U -1 [D | Ds] C)
  B U Ds C -> (q.coerce-int-d B U 1 Ds C))
(define q.coerce-int-d B U Sg Ds C -> (q.coerce-int-k (q.digit-class Ds) B U Sg Ds C))
(define q.coerce-int-k
  all B U Sg Ds C -> (let V (trap-error (q.digits Ds 0 Sg) (/. E overflow))
                       (if (= V overflow) [err out-of-range] (q.coerce-int B U V C)))
  none _ _ _ _ _ -> [err bad-param]
  mixed _ _ _ _ C -> (q.refuse "an int spelling" C))
(define q.digits
  [] V _ -> V
  [D | Ds] V 1 -> (q.digits Ds (k.add (k.mul10 V) (- D 48)) 1)
  [D | Ds] V -1 -> (q.digits Ds (k.sub (k.mul10 V) (- D 48)) -1))
(define q.in-int? B U V -> (and (k.le (q.int-lo B U) V) (k.le V (q.int-hi B U))))
(define q.int-lo B true -> 0
  B false -> (k.sub (k.sub 0 (sir.ones (- B 1))) 1))
(define q.int-hi B true -> (sir.ones B)
  B false -> (sir.ones (- B 1)))

\\ decimal(p,s): [+-]digits[.digits], rounded half away from zero to s places, |v| < 10^(p-s), and
\\ v >= 0 when unsigned. Only s+1 fraction digits decide the rounding; an integer part longer than
\\ p-s digits (leading zeros aside) is out of range before any arithmetic
(define q.coerce-dec
  P S U [43 | Cs] C -> (q.coerce-dec-m P S U 1 Cs C)
  P S U [45 | Cs] C -> (q.coerce-dec-m P S U -1 Cs C)
  P S U Cs C -> (q.coerce-dec-m P S U 1 Cs C))
(define q.coerce-dec-m P S U Sg Cs C ->
  (let Ip (q.upto 46 Cs)
       Fp (q.after 46 Cs)
    (if (and (q.all-digits? Ip) (and (q.all-digits? Fp) (cons? (append Ip Fp))))
        (q.dec-value P S U Sg (q.strip0 Ip) Fp)
        (if (q.no-digit? Cs) [err bad-param] (q.refuse "a decimal spelling" C)))))
(define q.upto
  _ [] -> []
  X [X | _] -> []
  X [Y | Ys] -> [Y | (q.upto X Ys)])
(define q.after
  _ [] -> []
  X [X | Ys] -> (if (element? X Ys) [X] Ys)
  X [_ | Ys] -> (q.after X Ys))
(define q.strip0
  [48 | Ds] -> (q.strip0 Ds)
  Ds -> Ds)
(define q.dec-value P S U Sg Ip Fp ->
  (if (> (length Ip) (- P S)) [err out-of-range]
      (let N (+ (q.nat (append Ip (q.take-pad S Fp)) 0) (if (q.round-up? (q.drop-n S Fp)) 1 0))
           R (* Sg N)
        (if (or (>= N (q.scale 1 P)) (and U (< R 0))) [err out-of-range] [ok [dec R S]]))))
(define q.nat
  [] V -> V
  [D | Ds] V -> (q.nat Ds (+ (* 10 V) (- D 48))))
(define q.take-pad
  0 _ -> []
  N [] -> [48 | (q.take-pad (- N 1) [])]
  N [D | Ds] -> [D | (q.take-pad (- N 1) Ds)])
(define q.drop-n
  0 Ds -> Ds
  _ [] -> []
  N [_ | Ds] -> (q.drop-n (- N 1) Ds))
(define q.round-up?
  [D | _] -> (>= D 53)
  [] -> false)

\\ text: utf8mb3/utf8mb4 only; NUL refused; a varchar past n is cut when the rest is spaces, else
\\ too-long; utf8mb3 above U+FFFF is bad-string (both may hold); *text by its byte limit
(define q.coerce-text Kind N Cs Cps C ->
  (if (not (element? Cs [utf8mb3 utf8mb4])) (q.refuse "text writes on charset" [C Cs])
      (if (element? 0 Cps) (q.refuse "NUL in a text literal" C)
          (let Stored (q.text-stored Kind N Cps C)
               Bad (and (= Cs utf8mb3) (q.any-above 65535 Cps))
            (q.text-result Stored Bad)))))
(define q.text-result
  fail true -> [err bad-string too-long]
  fail false -> [err too-long]
  _ true -> [err bad-string]
  Cps false -> [ok [t Cps []]])
(define q.any-above
  _ [] -> false
  M [X | Xs] -> (or (> X M) (q.any-above M Xs)))
(define q.text-stored
  varchar N Cps _ -> (q.varchar-cut (q.split-at N Cps []))
  Kind _ Cps C -> (if (<= (q.utf8-len Cps) (q.byte-limit Kind C)) Cps (q.refuse "text past its byte limit" C))
    where (element? Kind [tinytext text mediumtext longtext])
  Kind _ _ C -> (q.refuse "a text kind not modelled" [C Kind]))
\\ [Head Rest] with Head the first N characters; a rest of spaces only is cut, any other rest fails
(define q.split-at
  0 Cps Acc -> [(reverse Acc) Cps]
  _ [] Acc -> [(reverse Acc) []]
  N [X | Xs] Acc -> (q.split-at (- N 1) Xs [X | Acc]))
(define q.varchar-cut
  [H Rest] -> (if (q.all-sp? Rest) H fail))
(define q.take-n
  0 _ -> []
  N [X | Xs] -> [X | (q.take-n (- N 1) Xs)])
(define q.all-sp?
  [] -> true
  [32 | Xs] -> (q.all-sp? Xs)
  _ -> false)
(define q.byte-limit tinytext _ -> 255  text _ -> 65535  mediumtext _ -> 16777215  longtext _ -> 4294967295)
(define q.utf8-len
  [] -> 0
  [X | Xs] -> (+ (q.utf8-1 X) (q.utf8-len Xs)))
(define q.utf8-1 X -> (if (< X 128) 1 (if (< X 2048) 2 (if (< X 65536) 3 4))))

\\ date YYYY-MM-DD (Gregorian, year >= 1); datetime/timestamp YYYY-MM-DD HH:MM:SS, hour <= 23;
\\ timestamp within 1970-01-01 00:00:01 .. 2038-01-19 03:14:07; hour 24 / second 60 refused
(define q.coerce-date
  Cps C -> (if (q.ymd-ok? (q.nat (q.slice 0 4 Cps) 0) (q.nat (q.slice 5 2 Cps) 0) (q.nat (q.slice 8 2 Cps) 0))
               [ok [t Cps []]] [err bad-date])
    where (q.shape? [d d d d 45 d d 45 d d] Cps)
  Cps C -> (if (q.no-digit? Cps) [err bad-date] (q.refuse "a date spelling" C)))
(define q.shape?
  [] [] -> true
  [d | Ss] [X | Xs] -> (and (q.digit? X) (q.shape? Ss Xs))
  [S | Ss] [S | Xs] -> (q.shape? Ss Xs)
  _ _ -> false)
(define q.coerce-dt
  Ts Cps C -> (q.dt-check Ts Cps (q.nat (q.slice 0 4 Cps) 0) (q.nat (q.slice 5 2 Cps) 0) (q.nat (q.slice 8 2 Cps) 0)
                          (q.nat (q.slice 11 2 Cps) 0) (q.nat (q.slice 14 2 Cps) 0) (q.nat (q.slice 17 2 Cps) 0) C)
    where (q.shape? [d d d d 45 d d 45 d d 32 d d 58 d d 58 d d] Cps)
  _ Cps C -> (if (q.no-digit? Cps) [err bad-date] (q.refuse "a datetime spelling" C)))
(define q.slice I N Cps -> (q.take-n N (q.drop-n I Cps)))
(define q.dt-check Ts Cps Y Mo D H Mi S C ->
  (if (or (= H 24) (= S 60)) (q.refuse "hour 24 or second 60" C)
      (if (and (q.ymd-ok? Y Mo D) (and (<= H 23) (and (<= Mi 59) (and (<= S 59) (q.ts-range? Ts Cps)))))
          [ok [t Cps []]]
          [err bad-date])))
(define q.ts-range?
  false _ -> true
  true Cps -> (and (q.cp-le (tail (g2s.text-cps "1970-01-01 00:00:01")) Cps)
                   (q.cp-le Cps (tail (g2s.text-cps "2038-01-19 03:14:07")))))
(define q.ymd-ok? Y M D -> (and (>= Y 1) (and (>= M 1) (and (<= M 12) (and (>= D 1) (<= D (q.mdays M Y)))))))
(define q.mdays
  2 Y -> (if (q.leap? Y) 29 28)
  M _ -> 30 where (element? M [4 6 9 11])
  _ _ -> 31)
(define q.leap? Y -> (and (= 0 (shen.mod Y 4)) (or (not (= 0 (shen.mod Y 100))) (= 0 (shen.mod Y 400)))))

\\ ---- keys: dup-key over the post rows, fk-missing over the written rows
(define q.key-cells Tb Row Cs -> (map (/. C (q.key-cell Tb Row C)) Cs))
(define q.key-cell Tb Row C -> (let I (q.cpos Tb C)
                                 (if (= (head (head (tail (nth (+ I 1) (q.tcols Tb))))) text) (q.refuse "a text key column" C)
                                     (nth (+ I 1) Row))))
(define q.dup-key? Tb Rows -> (q.dup-any? [(q.tprimary Tb) | (map (function tail) (q.tuniques Tb))] Tb Rows))
(define q.dup-any?
  [] _ _ -> false
  [[] | Ks] Tb Rows -> (q.dup-any? Ks Tb Rows)
  [K | Ks] Tb Rows -> (or (q.dup1? (q.non-null-keys Tb Rows K) []) (q.dup-any? Ks Tb Rows)))
(define q.non-null-keys
  _ [] _ -> []
  Tb [R | Rs] K -> (let Ks (q.key-cells Tb R K)
                     (if (element? null Ks) (q.non-null-keys Tb Rs K) [Ks | (q.non-null-keys Tb Rs K)])))
(define q.dup1?
  [] _ -> false
  [K | Ks] Seen -> (or (element? K Seen) (q.dup1? Ks [K | Seen])))
(define q.fk-missing?
  [] _ _ _ -> false
  [[_ Cs Rt Rcs] | Fks] Tb Db Written -> (or (q.fk-miss1 Written Tb Cs (q.dtable Rt) Rcs (q.rows Db Rt))
                                             (q.fk-missing? Fks Tb Db Written)))
(define q.fk-miss1
  [] _ _ _ _ _ -> false
  [R | Rs] Tb Cs Ptb Rcs Prows -> (let Vs (q.key-cells Tb R Cs)
                                    (or (and (not (element? null Vs)) (not (q.has-parent Prows Ptb Rcs Vs)))
                                        (q.fk-miss1 Rs Tb Cs Ptb Rcs Prows))))
(define q.has-parent
  [] _ _ _ -> false
  [P | Ps] Ptb Rcs Vs -> (or (= (q.key-cells Ptb P Rcs) Vs) (q.has-parent Ps Ptb Rcs Vs)))
(define q.referenced?
  _ _ [] -> false
  T C [[_ _ _ _ Fks _] | Tbs] -> (or (q.ref-in T C Fks) (q.referenced? T C Tbs)))
(define q.ref-in
  _ _ [] -> false
  T C [[_ _ T Rcs] | Fks] -> (or (element? C Rcs) (q.ref-in T C Fks))
  T C [_ | Fks] -> (q.ref-in T C Fks))

\\ the classes in their canonical (sorted) order, each once
(define q.class-order -> [bad-date bad-param bad-string dup-key fk-missing not-null out-of-range too-long])
(define q.sort-classes S -> (q.keep-in (q.class-order) S))
(define q.keep-in
  [] _ -> []
  [C | Cs] S -> (if (element? C S) [C | (q.keep-in Cs S)] (q.keep-in Cs S)))
(define q.errs
  [] -> []
  [[err | Cs] | Xs] -> (append Cs (q.errs Xs))
  [_ | Xs] -> (q.errs Xs))
\\ -> [ok Affected LastId Db'] or [err S Db0]
(define q.finish Tb Rows Written Errs Result Db0 ->
  (let Post (q.put-rows Db0 (head Tb) Rows)
       S (q.sort-classes (append Errs (append (if (q.dup-key? Tb Rows) [dup-key] [])
                                              (if (q.fk-missing? (q.tfks Tb) Tb Post Written) [fk-missing] []))))
    (if (= S []) (append Result [Post]) [err S Db0])))

\\ ---- statements on the database; Clock the statement's [clock I]
(define q.insert-row Tb Cs Vs N0 Draw Clock ->
  (map (/. Col (q.coerce Col (q.insert-val (head Col) Cs Vs (q.assq-or (head Col) (q.tdefaults Tb) none) N0 Clock)))
       (q.tcols Tb)))
(define q.insert-val
  C Cs Vs D N0 Clock -> (nth (+ 1 (q.index C Cs 0)) Vs) where (element? C Cs)
  _ _ _ none _ _ -> null
  _ _ _ [identity] N0 _ -> (k.add N0 1)
  _ _ _ [db-clock] _ Clock -> Clock
  _ _ _ [[lit V]] _ _ -> V
  C _ _ D _ _ -> (q.refuse "a default" [C D]))
(define q.oks
  [] -> []
  [[ok V] | Xs] -> [V | (q.oks Xs)])
(define q.dml-insert Db T Cs Vs Clock ->
  (let Tb (q.dtable T)
       Known (map (/. C (q.cpos Tb C)) Cs)
       Once (if (q.dup1? (map (/. C [C]) Cs) []) (q.refuse "a column listed twice" T) ok)
       Idc (q.identity-col Tb)
       Drawn (if (and (cons? Idc) (element? (head Idc) Cs)) (q.refuse "an explicit identity in a transaction" T) ok)
       Draw (cons? Idc)
       N0 (q.counter Db T)
       Row (q.insert-row Tb Cs Vs N0 Draw Clock)
       Errs (q.errs Row)
       Good (if (= Errs []) [(q.oks Row)] [])
       Db0 (if Draw (q.put-counter Db T (k.add N0 1)) Db)
    (q.finish Tb (append (q.rows Db T) Good) Good Errs [ok (length Good) (if Draw (k.add N0 1) null)] Db0)))
(define q.identity-col Tb -> (q.identity-col-h (q.tdefaults Tb) Tb))
(define q.identity-col-h
  [] _ -> []
  [[C identity] | _] Tb -> (if (and (element? C (q.tprimary Tb)) (= (head (q.ctype-of Tb C)) int)) [C]
                               (q.refuse "an identity column that is not an int primary key" C))
  [_ | Ds] Tb -> (q.identity-col-h Ds Tb))

\\ a row's environment for WHERE and the assigned values: [C V Type], Type the column's family
\\ a row's environment for WHERE and the written values: [[col C] V Family] (the column type's head),
\\ ahead of the statement's scope (a bare name is the column when TABLE has one, (arg X) the binding)
(define q.row-env Tb Row -> (q.zip3 (map (/. Cd [col (head Cd)]) (q.tcols Tb)) Row (map (/. Cd (head (head (tail Cd)))) (q.tcols Tb))))
(define q.dml-ev
  [add A B] Env -> (q.arith add (q.dml-ev A Env) (q.dml-ev B Env))
  [sub A B] Env -> (q.arith sub (q.dml-ev A Env) (q.dml-ev B Env))
  E Env -> (fst (q.ev E Env)))
\\ int64 arithmetic; past int64 the value is [overflow], which no int column holds (q-interp's exact
\\ sum is out of range of every modelled int type)
(define q.arith
  _ null _ -> null
  _ _ null -> null
  _ [overflow] _ -> [overflow]
  _ _ [overflow] -> [overflow]
  add A B -> (trap-error (k.add A B) (/. E [overflow])) where (and (q.int? A) (q.int? B))
  sub A B -> (trap-error (k.sub A B) (/. E [overflow])) where (and (q.int? A) (q.int? B))
  _ A B -> (q.refuse "arithmetic on a non-integer value" [A B]))
(define q.update Kind Db T Pred Asg Tch Scope ->
  (let Tb (q.dtable T)
       Ws (append Asg Tch)
       Keys (map (/. W (q.no-key-write Tb T (head W))) Ws)
       Once (if (q.dup1? (map (/. W [(head W)]) Ws) []) (q.refuse "a column written twice" T) ok)
       Touch (map (/. W (q.touch-ok Tb W Scope)) Tch)
       Old (q.rows Db T)
       New (map (/. R (q.update-row Kind Tb Pred Asg Tch R Scope)) Old)
       OkNew (map (/. N (q.ok-new N)) New)
    (q.finish Tb (q.merge Old OkNew) (q.written OkNew) (q.new-errs New)
              [ok (q.changed Old OkNew) null] Db)))
(define q.no-key-write Tb T C ->
  (if (or (element? C (q.tprimary Tb)) (or (q.in-uniques C (q.tuniques Tb)) (q.referenced? T C (value l2.dschema))))
      (q.refuse "an update of a key or referenced column" C)
      ok))
(define q.in-uniques
  _ [] -> false
  C [[_ | Cs] | Us] -> (or (element? C Cs) (q.in-uniques C Us)))
(define q.touch-ok Tb [C E] Scope ->
  (let V (q.dml-ev E Scope)
       R (q.coerce (nth (+ 1 (q.cpos Tb C)) (q.tcols Tb)) V)
    (if (= (head R) ok) ok (q.refuse "a touch value that fails its column" C))))
\\ -> none (not selected) or [Errs NewRow]
(define q.update-row Kind Tb Pred Asg Tch R Scope ->
  (let Env (append (q.row-env Tb R) Scope)
    (if (= (q.pr Pred Env) tt)
        (let A (q.cells Tb Asg Env)
             H (q.cells Tb Tch Env)
             Dirty (or (= Kind update-present) (q.any-dirty A R))
          [(append (q.errs (map (function tail) A)) (q.errs (map (function tail) H)))
           (q.write-row (if Dirty (append A H) []) R 0)])
        none)))
\\ [Pos | Coerced] per written column
(define q.cells
  _ [] _ -> []
  Tb [[C E] | Ws] Env -> (let I (q.cpos Tb C)
                           [[I | (q.coerce (nth (+ 1 I) (q.tcols Tb)) (q.dml-ev E Env))] | (q.cells Tb Ws Env)]))
(define q.any-dirty
  [] _ -> false
  [[P | X] | Xs] R -> (or (not (= X [ok (nth (+ P 1) R)])) (q.any-dirty Xs R)))
(define q.write-row
  _ [] _ -> []
  Ws [V | Vs] I -> [(q.written-val I Ws V) | (q.write-row Ws Vs (+ I 1))])
(define q.written-val
  _ [] V -> V
  I [[I ok W] | _] _ -> W
  I [[I | _] | _] V -> V
  I [_ | Ws] V -> (q.written-val I Ws V))
(define q.ok-new
  none -> none
  [[] Row] -> Row
  _ -> none)
(define q.merge
  [] [] -> []
  [R | Rs] [none | Ns] -> [R | (q.merge Rs Ns)]
  [_ | Rs] [N | Ns] -> [N | (q.merge Rs Ns)])
(define q.written
  [] -> []
  [none | Ns] -> (q.written Ns)
  [N | Ns] -> [N | (q.written Ns)])
(define q.new-errs
  [] -> []
  [none | Ns] -> (q.new-errs Ns)
  [[Es _] | Ns] -> (append Es (q.new-errs Ns)))
(define q.changed
  [] [] -> 0
  [_ | Rs] [none | Ns] -> (q.changed Rs Ns)
  [R | Rs] [N | Ns] -> (+ (if (= R N) 0 1) (q.changed Rs Ns)))

\\ ---- a transaction: the op's (tx S ...) body, in order
(define q.op-steps N -> (q.tx-steps (head (tail (sir.one body (q.find op N (value q.forms)) fail)))))
(define q.tx-steps
  [tx | Ss] -> Ss
  X -> (q.err "an L2 op body is one (tx S ...)" X))
\\ a statement step: [Mode Stmt], Mode fail | continue
(define q.mode
  [swallow [as _] [catches sql] S] -> [continue S]
  [Kind X T | Rest] -> [fail [Kind X T | Rest]] where (q.fail-arm? Rest)
  S -> (q.err "an L2 statement needs (on (sql-err E) (fail ...)) or a sql swallow" S))
(define q.fail-arm?
  [] -> false
  [[on [sql-err _] [fail | _]]] -> true
  [_ | Rs] -> (q.fail-arm? Rs))
(define q.clause
  K [] -> []
  K [[K | Xs] | _] -> Xs
  K [_ | Rs] -> (q.clause K Rs))

\\ a statement in the op's scope Env ([Name Value Type] bindings) -> [ok Aff Last Db'] | [err S Db*]
(define q.stmt
  [insert _ T [values | Vs] | _] Db Clock Env -> (q.dml-insert Db T (map (function head) Vs)
                                                        (map (/. V (q.dml-ev (head (tail V)) Env)) Vs) Clock)
  [Kind _ T [where P] [assign | As] | Rest] Db Clock Env -> (q.update Kind Db T P As (q.clause touch Rest) Env)
    where (element? Kind [update-present update-dirty])
  S _ _ _ -> (q.err "no L2 meaning for the statement" S))

\\ the lock key: [Id P], P inside the template's declared range
(define q.lock-key N P ->
  (let Tp (q.assq N (value l2.templates))
    (if (and (q.int? P) (and (k.le (head (tail Tp)) P) (k.le P (head (tail (tail Tp))))))
        [(head Tp) P]
        (q.refuse "a lock parameter outside its template's range" [N P]))))

\\ run the steps from I. Sps the open op savepoints' databases, Held the lock counts, Cx [Db0 Others]
\\ (the database at the transaction's start, the keys other sessions hold); Tr and Hs newest first.
\\ -> [Trace Outcome Db Helds]
(define q.run-tx Ss I Db Others -> (q.steps Ss I Db [] [] [Db Others] [] []))
(define q.steps
  [] I Db [] Held _ Tr Hs -> [(reverse Tr) [commit] Db (reverse Hs)]
  [] _ _ _ _ _ _ _ -> (q.refuse "an op savepoint left open" [])
  [[lock _ N K] | Ss] I Db Sps Held Cx Tr Hs ->
    (let Key (q.lock-key N (fst (q.ev K [])))
         Got (if (or (> (q.assq-or Key Held 0) 0) (not (element? Key (head (tail Cx))))) 1 0)
         Held2 (if (= Got 1) (q.set-assq Key (+ 1 (q.assq-or Key Held 0)) Held) Held)
      (q.steps Ss (+ I 1) Db Sps Held2 Cx [[lock Got] | Tr] [Held2 | Hs]))
  [[savepoint _] | Ss] I Db Sps Held Cx Tr Hs -> (q.steps Ss (+ I 1) Db [Db | Sps] Held Cx [[sp] | Tr] [Held | Hs])
  [[release _] | Ss] I Db [_ | Sps] Held Cx Tr Hs -> (q.steps Ss (+ I 1) Db Sps Held Cx [[sp] | Tr] [Held | Hs])
  [[rollback-to _] | Ss] I Db [S | Sps] Held Cx Tr Hs -> (q.steps Ss (+ I 1) (q.keep-counters Db S) Sps Held Cx [[sp] | Tr] [Held | Hs])
  [S | Ss] I Db Sps Held Cx Tr Hs -> (q.stmt-step (q.mode S) Ss I Db Sps Held Cx Tr Hs))
(define q.stmt-step
  [fail _] _ _ _ [_ | _] _ _ _ _ -> (q.refuse "a fail statement inside an op savepoint" [])
  [Mode S] Ss I Db Sps Held Cx Tr Hs ->
    (let R (q.stmt S Db [clock I] [])
      (q.after-stmt Mode R Ss I Db Sps Held Cx Tr Hs)))
(define q.after-stmt
  _ [ok A L Post] Ss I _ Sps Held Cx Tr Hs -> (q.steps Ss (+ I 1) Post Sps Held Cx [[ok A L] | Tr] [Held | Hs])
  continue [err S Post] Ss I _ Sps Held Cx Tr Hs -> (q.steps Ss (+ I 1) Post Sps Held Cx [[err | S] | Tr] [Held | Hs])
  fail [err S Post] _ I _ _ Held [Db0 _] Tr Hs -> [(reverse [[err | S] | Tr]) [rollback I] (q.keep-counters Post Db0) (reverse [Held | Hs])])

\\ ---- output: one line per fact, each prefixed with the case index
(define q.show
  null -> "NULL"
  true -> "true"
  false -> "false"
  [t Cps _] -> (cn "t:" (q.join-str "." (map (function str) Cps)))
  [dec N S] -> (cn "d:" (cn (str N) (cn "/" (str S))))
  [clock I] -> (cn "@clock" (str I))
  V -> (k.to-string V))
(define q.row-line Vs -> (q.join-str "|" (map (function q.show) Vs)))
(define q.step-line
  I [ok A L] -> (cn "STEP " (cn (str I) (cn " ok " (cn (str A) (cn " " (q.show L))))))
  I [err | S] -> (cn "STEP " (cn (str I) (cn " err " (q.join-str "," (map (function str) S)))))
  I [lock G] -> (cn "STEP " (cn (str I) (cn " lock " (str G))))
  I [sp] -> (cn "STEP " (cn (str I) " sp")))
(define q.held-line I H -> (cn "HELD " (cn (str I) (cn " " (q.join-str "," (q.held-items H))))))
(define q.held-items
  [] -> []
  [[[Id P] | N] | Hs] -> [(cn (str Id) (cn ":" (cn (k.to-string P) (cn "=" (str N))))) | (q.held-items Hs)])

(define q.emit
  _ [] -> done
  Out [L | Ls] -> (do (pr L Out) (pr (n->string 10) Out) (q.emit Out Ls)))
(define q.prefix
  _ [] -> []
  P [L | Ls] -> [(cn P L) | (q.prefix P Ls)])

\\ a query case: [q Name [[P V] ...]]; a tx case: [tx Name [Op ...] [[Template P] ...]]
(define q.case-lines
  [q N Binds] -> (q.rows-out (q.ordered? N) (q.query-rows N Binds) 0)
  [tx N Ops Elsewhere] -> (let Cx (map (/. E (q.lock-key (head E) (head (tail E)))) Elsewhere)
                            (q.tx-lines Ops 1 1 (value l2.db0) Cx []))
  C -> (q.err "an L2 case" C))
(define q.tx-lines
  [] _ _ Db _ Acc -> (append Acc (q.dump-lines Db))
  [Op | Ops] K I Db Cx Acc ->
    (let Ss (q.op-steps Op)
         R (q.run-tx Ss I Db Cx)
         Lines (q.prefix (cn "T" (cn (str K) " ")) (q.trace-lines (head R) (head (tail (tail (tail R)))) I (head (tail R))))
      (q.tx-lines Ops (+ K 1) (+ I (length Ss)) (head (tail (tail R))) Cx (append Acc Lines))))
(define q.trace-lines
  [] [] _ [commit] -> ["OUTCOME commit"]
  [] [] _ [rollback I] -> [(cn "OUTCOME rollback " (str I))]
  [T | Ts] [H | Hs] I O -> [(q.step-line I T) (q.held-line I H) | (q.trace-lines Ts Hs (+ I 1) O)])
(define q.dump-lines [Tables Cs] ->
  (append (q.dump-tables (map (function head) (value l2.dschema)) Tables)
          (map (/. C (cn "COUNTER " (cn (str (head C)) (cn " " (k.to-string (tail C)))))) (q.sort-counters Cs))))
(define q.dump-tables
  [] _ -> []
  [T | Ts] Tables -> (append (map (/. R (cn "TABLE " (cn (str T) (cn " " (q.row-line R))))) (q.assq-or T Tables []))
                             (q.dump-tables Ts Tables)))
\\ counters in schema order
(define q.sort-counters Cs -> (q.sort-c (map (function head) (value l2.dschema)) Cs))
(define q.sort-c
  [] _ -> []
  [T | Ts] Cs -> (let N (q.assq-or T Cs none) (if (= N none) (q.sort-c Ts Cs) [[T | N] | (q.sort-c Ts Cs)])))

\\ every case, each trapped (an error is one ERROR line, so the comparison names the case)
\\ the counts printed: cases, the logic-engine inferences (typing only: evaluation here is functional,
\\ so this is 0 unless something in the run typechecks) and the run time in seconds
(define q.l2-run Out ->
  (let I0 (inferences)
       T0 (get-time run)
       M (q.load-module)
       S (open Out out)
       K (q.run-cases (value l2.cases) 0 S)
       Closed (close S)
       Inf (- (inferences) I0)
       Secs (- (get-time run) T0)
    (do (pr (cn "L2 cases=" (cn (str K) (cn " inferences=" (cn (str Inf) (cn " secs=" (str Secs)))))) (stoutput)) (nl) K)))
(define q.run-cases
  [] K _ -> K
  [C | Cs] K S -> (do (q.emit S (q.prefix (cn (str K) " ") (q.case-out C))) (q.run-cases Cs (+ K 1) S)))
(define q.case-out C ->
  (trap-error (append (q.case-lines C) ["END"])
              (/. E [(cn "ERROR " (sir.one-line (error-to-string E)))])))

\\ ---- DX (G2S-DESIGN §2.5): every defn of the module, native (the define the defn macro made when
\\ the module was loaded typed) against sir-eval of its captured S-IR (machine.shen's sir.call), on
\\ the harness's arguments; an error on either side shows as ERROR
(define q.apply
  F [A] -> (F A)
  F [A | As] -> (q.apply (F A) As))
(define q.dx-show
  [none] -> "none"
  [some V] -> (cn "some:" (q.dx-show V))
  true -> "true"
  false -> "false"
  S -> S where (string? S)
  V -> (k.to-string V))
(define q.dx-line [F | As] ->
  (let N (trap-error (q.dx-show (q.apply (function F) As)) (/. E "ERROR"))
       V (trap-error (q.dx-show (sir.call (sir.fn F (value sir.fns)) As)) (/. E "ERROR"))
    (cn "DX " (cn (str F) (cn " " (cn (q.join-str " " (map (function q.dx-show) As))
                                     (cn " native=" (cn N (cn " sir=" V)))))))))
(define q.dx-run Out ->
  (let Fs (sir.module-forms)
       Fns (set sir.fns (sir.heads fn Fs))
       Tys (set sir.types (sir.heads type Fs))
       S (open Out out)
       Done (q.emit S (map (function q.dx-line) (value dx.cases)))
       Closed (close S)
    (do (pr (cn "DX calls=" (str (length (value dx.cases)))) (stoutput)) (nl) done)))
