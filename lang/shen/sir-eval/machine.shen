\\ sir-eval, machines (G2S-05; G2S-DESIGN §0.2 "executable spec", §3.4 L0; INTEGRATION §6.2).
\\ tcb-report class: checked (a test oracle; no Shen result raises a status). Differential: L0,
\\ compiler/lang/g2s-kx.rkt --suite l0 (byte-equal to the golden-pinned oracle-expected of ledger v1
\\ and v2, and to k-step D-conc over dsl-read's typed core of the same source). Mutants:
\\ checks/mutants/SM-0.patch (raw + in k.add), SM-0F.patch (frames number-parsed), SM-1.patch
\\ (le evaluated as k.lt), and the reverse M1 (kir-interp's <= as <, caught here).
\\
\\ Input: the S-IR of a module, exactly the datums the Shen reader (lang/shen/kernel/sir.shen) builds
\\ and prints for G-READ: (g2s.canon (g2s.uncons (g2s.sir-form ...))). Never printed S-IR read back.
\\ Values: int64 as int64.shen's canonical limbs (k.add/k.sub/k.cmp; overflow is g2s.range), booleans
\\ true/false, arrays as lists of int64, options as [none] / [some V].
\\ Meaning (the K-IR D-conc reading of the same forms, kir-interp.rkt k-step):
\\   dispatch  the transition whose 0-based source index equals the selector value; none -> reject
\\   fire      guard true -> every state field updated (its update, or unchanged), tag = index;
\\             guard false -> the reject frame (state unchanged, tag = (reject n))
\\   and/or    n-ary, left to right, short-circuit (K-IR's binary `and` nests to the right)
\\   get/put   an index outside 0..len-1 is an error (K-IR obliges it; never silently 0)
\\   defn      a call matches the clauses in order (_ , Variables, integer, true/false, none,
\\             (some P)); a guard (where G) must hold; no clause matching is an error
\\ Frames are read as bytes and every token becomes a decimal string, parsed by k.i64-of-string
\\ (G2S-DESIGN §1.2: the Shen reader turns 9223372036854775807 into a float). Output lines are the
\\ state cells then the tag, single spaces, k.to-string, written to a file the harness compares.
\\ Loaded with (tc -) after int64.shen, printer.shen, forms.shen and sir.shen.
\\
\\   (g2s.sir-begin) -l MODULE (sir.l0-run MACHINE "IN" "OUT") -> prints "L0 MACHINE frames=N"

(define sir.err S X -> (simple-error (cn "g2s.sir-eval: " (cn S (cn " " (g2s.print-sir X))))))

\\ ---- the module's S-IR (the forms sir.shen captured; syntax forms yield none)
(define sir.module-forms ->
  (let Fs (reverse (value g2s.sir-forms))
       Ts (g2s.sir-templates Fs 0 [])
    (sir.forms-h Ts Fs 0)))
(define sir.forms-h
  _ [] _ -> []
  Ts [F | Fs] I -> (sir.forms-h Ts Fs (+ I 1)) where (= (head F) syntax)
  Ts [F | Fs] I -> [(g2s.canon (g2s.uncons (g2s.sir-form Ts I F))) | (sir.forms-h Ts Fs (+ I 1))])

(define sir.heads
  _ [] -> []
  H [[H | R] | Fs] -> [[H | R] | (sir.heads H Fs)]
  H [_ | Fs] -> (sir.heads H Fs))
(define sir.one
  H Cs D -> (let Xs (sir.heads H Cs)
              (if (= Xs []) (if (= D fail) (sir.err "missing clause" H) D)
                  (if (= (tail Xs) []) (head Xs) (sir.err "two clauses" H)))))

(define sir.find-machine
  N [] -> (sir.err "no machine" N)
  N [[machine N | Cls] | _] -> Cls
  N [_ | Fs] -> (sir.find-machine N Fs))

\\ ---- machine: [Fields Selector Inputs Reject Transitions], Fields [[Name Len] ...]
(define sir.machine N ->
  (let Fs (sir.module-forms)
       _ (set sir.fns (sir.heads fn Fs))
       _ (set sir.types (sir.heads type Fs))
       Cls (sir.find-machine N Fs)
    [(map (/. F (sir.field F)) (tail (sir.one state Cls fail)))
     (head (tail (sir.one selector Cls fail)))
     (map (/. P (head P)) (tail (sir.one input Cls [input])))
     (sir.lit (head (tail (sir.one reject Cls fail))))
     (sir.heads transition Cls)]))
(define sir.field
  [F [array _ N] | _] -> [F N] where (and (symbol? F) (and (integer? N) (> N 0)))
  X -> (sir.err "bad state field" X))
(define sir.lit
  N -> N where (integer? N)
  [i64 S] -> (k.i64-of-string S)
  X -> (sir.err "not an integer literal" X))

\\ ---- frames: [cells of each field ...] selector inputs ...
(define sir.bind
  [[F N] | Fs] Sel Ins Ws Env -> (let Cs (sir.take N Ws)
                                   (sir.bind Fs Sel Ins (sir.drop N Ws) [[F Cs] | Env]))
  [] Sel Ins [W | Ws] Env -> (sir.bind-ins Ins Ws [[Sel W] | Env])
  _ _ _ _ _ -> (simple-error "g2s.sir-eval: short frame"))
(define sir.bind-ins
  [] [] Env -> Env
  [I | Is] [W | Ws] Env -> (sir.bind-ins Is Ws [[I W] | Env])
  _ _ _ -> (simple-error "g2s.sir-eval: frame length"))
(define sir.take
  0 _ -> []
  N [W | Ws] -> [W | (sir.take (- N 1) Ws)]
  _ _ -> (simple-error "g2s.sir-eval: short frame"))
(define sir.drop
  0 Ws -> Ws
  N [_ | Ws] -> (sir.drop (- N 1) Ws)
  _ _ -> (simple-error "g2s.sir-eval: short frame"))

\\ one step: the output words (state cells then the tag)
(define sir.step M Ws ->
  (let Fields (head M)
       Sel (head (tail M))
       Env (sir.bind Fields Sel (head (tail (tail M))) Ws [])
    (sir.dispatch M Env (sir.lookup Sel Env) 0 (head (tail (tail (tail (tail M))))))))
(define sir.dispatch
  M Env _ _ [] -> (sir.reject M Env)
  M Env E I [T | Ts] -> (sir.fire M Env I T) where (k.eq E I)
  M Env E I [_ | Ts] -> (sir.dispatch M Env E (+ I 1) Ts))
(define sir.reject M Env -> (append (sir.cells (head M) Env) [(head (tail (tail (tail M))))]))
(define sir.cells
  [] _ -> []
  [[F _] | Fs] Env -> (append (sir.lookup F Env) (sir.cells Fs Env)))
(define sir.fire M Env I [transition _ | Cls] ->
  (if (sir.bool (sir.ev Env (head (tail (sir.one guard Cls fail)))))
      (let Ups (tail (sir.one update Cls [update]))
        (append (sir.new-cells (head M) Ups Env) [I]))
      (sir.reject M Env)))
(define sir.new-cells
  [] _ _ -> []
  [[F N] | Fs] Ups Env -> (append (sir.new-field F N (sir.up F Ups) Env) (sir.new-cells Fs Ups Env)))
(define sir.up
  F [] -> []
  F [[F E] | _] -> [E]
  F [_ | Us] -> (sir.up F Us))
(define sir.new-field
  F _ [] Env -> (sir.lookup F Env)
  F N [E] Env -> (let V (sir.ev Env E)
                   (if (and (cons? V) (= (length V) N)) V (sir.err "update is not the field's array" E))))

(define sir.bool
  true -> true
  false -> false
  X -> (sir.err "not a boolean" X))

(define sir.lookup
  X [] -> (sir.err "unbound name" X)
  X [[X V] | _] -> V
  X [_ | Env] -> (sir.lookup X Env))

\\ ---- expressions
(define sir.ev
  _ X -> X where (integer? X)
  _ true -> true
  _ false -> false
  _ [i64 S] -> (k.i64-of-string S)
  Env [add A B] -> (k.add (sir.ev Env A) (sir.ev Env B))
  Env [sub A B] -> (k.sub (sir.ev Env A) (sir.ev Env B))
  Env [eq A B] -> (sir.teq (sir.ev Env A) (sir.ev Env B))
  Env [ne A B] -> (not (sir.teq (sir.ev Env A) (sir.ev Env B)))
  Env [le A B] -> (k.le (sir.ev Env A) (sir.ev Env B))
  Env [lt A B] -> (k.lt (sir.ev Env A) (sir.ev Env B))
  Env [ge A B] -> (k.ge (sir.ev Env A) (sir.ev Env B))
  Env [gt A B] -> (k.gt (sir.ev Env A) (sir.ev Env B))
  Env [min2 A B] -> (let X (sir.ev Env A) Y (sir.ev Env B) (if (k.le X Y) X Y))
  Env [max2 A B] -> (let X (sir.ev Env A) Y (sir.ev Env B) (if (k.le X Y) Y X))
  Env [and | Xs] -> (sir.and Env Xs)
  Env [or | Xs] -> (sir.or Env Xs)
  Env [not A] -> (not (sir.bool (sir.ev Env A)))
  Env [if C A B] -> (if (sir.bool (sir.ev Env C)) (sir.ev Env A) (sir.ev Env B))
  Env [let X V B] -> (sir.ev [[X (sir.ev Env V)] | Env] B) where (symbol? X)
  Env [get A I] -> (sir.nth (sir.ev Env A) (sir.ev Env I) [get A I])
  Env [put A I V] -> (sir.put (sir.ev Env A) (sir.ev Env I) (sir.ev Env V) [put A I V])
  Env [sum A] -> (sir.sum (sir.ev Env A))
  _ [ctor none] -> [none]
  Env [ctor some X] -> [some (sir.ev Env X)]
  Env [some-is X V] -> (sir.some-is (sir.ev Env X) (sir.ev Env V))
  Env [k.fits? X Ty] -> (sir.fits? (sir.ev Env X) (sir.int-range Ty))
  _ [enum _ L] -> L
  Env [field X F] -> (sir.rfield F (sir.ev Env X))
  Env [get-or X D] -> (sir.get-or (sir.ev Env X) (sir.ev Env D))
  Env [record | Fs] -> [rec | (map (/. P [(head P) (sir.ev Env (head (tail P)))]) Fs)]
  Env [case X | Arms] -> (sir.case Arms (sir.ev Env X) Env)
  Env X -> (sir.lookup X Env) where (symbol? X)
  Env [F | As] -> (sir.call (sir.fn F (value sir.fns)) (map (/. A (sir.ev Env A)) As)) where (symbol? F)
  _ X -> (sir.err "no machine-level meaning for" X))

(define sir.and
  _ [] -> true
  Env [X | Xs] -> (if (sir.bool (sir.ev Env X)) (sir.and Env Xs) false))
(define sir.or
  _ [] -> false
  Env [X | Xs] -> (if (sir.bool (sir.ev Env X)) true (sir.or Env Xs)))

\\ an index is a small int64 in 0..len-1, else an error
(define sir.nth
  [X | _] 0 _ -> X
  [_ | Xs] I E -> (sir.nth Xs (- I 1) E) where (and (integer? I) (> I 0))
  _ _ E -> (sir.err "index out of range in" E))
(define sir.put
  [_ | Xs] 0 V _ -> [V | Xs]
  [X | Xs] I V E -> [X | (sir.put Xs (- I 1) V E)] where (and (integer? I) (> I 0))
  _ _ _ E -> (sir.err "index out of range in" E))
(define sir.sum
  [X] -> X
  [X | Xs] -> (k.add X (sir.sum Xs)))

\\ typed equality: int64 by k.eq, an enum label or boolean by =, an option by its payload, a record
\\ field by field (by name: a record expression may list its fields in any order)
(define sir.teq
  [rec | Fs] [rec | Gs] -> (and (= (length Fs) (length Gs)) (sir.rec-eq Fs Gs))
  [some X] [some Y] -> (sir.teq X Y)
  [some _] _ -> false
  [none] Y -> (= Y [none])
  X Y -> (= X Y) where (or (symbol? X) (boolean? X))
  X Y -> (k.eq X Y))
(define sir.rec-eq
  [] _ -> true
  [[F X] | Fs] Gs -> (and (sir.teq X (sir.rfield F [rec | Gs])) (sir.rec-eq Fs Gs)))
(define sir.rfield
  F [rec | Ps] -> (sir.rfield-h F Ps)
  F X -> (sir.err (cn "field " (cn (str F) " of a non-record")) X))
(define sir.rfield-h
  F [] -> (sir.err "no record field" F)
  F [[F V] | _] -> V
  F [_ | Ps] -> (sir.rfield-h F Ps))
(define sir.get-or
  [some X] _ -> X
  [none] D -> D
  X _ -> (sir.err "get-or on a non-option" X))
\\ case: an enum label's arm (L E), an option's (ctor some E) / (ctor none E), else (else E)
(define sir.case
  [] V _ -> (sir.err "no case arm for" V)
  [[ctor some E] | Arms] V Env -> (if (cons? V) (if (= (head V) some) (sir.ev Env E) (sir.case Arms V Env)) (sir.case Arms V Env))
  [[ctor none E] | Arms] V Env -> (if (= V [none]) (sir.ev Env E) (sir.case Arms V Env))
  [[else E] | _] _ Env -> (sir.ev Env E)
  [[L E] | Arms] V Env -> (if (= L V) (sir.ev Env E) (sir.case Arms V Env)))

(define sir.some-is
  [some X] V -> (k.eq X V)
  [none] _ -> false
  X _ -> (sir.err "some-is on a non-option" X))
(define sir.fits? X [Lo Hi] -> (and (k.le Lo X) (k.le X Hi)))

\\ an int type's [Lo Hi], as dsl-read's tclass: i64, (int W signed|unsigned (min m) (max n)), a
\\ named type, (newtype T)
(define sir.int-range
  i64 -> [(k.sub (k.sub 0 (sir.ones 63)) 1) (sir.ones 63)]
  [int W signed | Opts] -> [(sir.opt min Opts (k.sub (k.sub 0 (sir.ones (- W 1))) 1)) (sir.opt max Opts (sir.ones (- W 1)))]
  [int W unsigned | Opts] -> [(sir.opt min Opts 0) (sir.opt max Opts (sir.ones (if (> W 63) 63 W)))]
  [newtype T] -> (sir.int-range T)
  T -> (sir.int-range (sir.type-def T (value sir.types))) where (symbol? T)
  T -> (sir.err "not an int type" T))
(define sir.type-def
  T [] -> (sir.err "unknown type" T)
  T [[type T D] | _] -> D
  T [_ | Ts] -> (sir.type-def T Ts))
(define sir.opt
  _ [] D -> D
  K [[K V] | _] _ -> (sir.lit V)
  K [_ | Os] D -> (sir.opt K Os D))
\\ 2^N - 1 for N <= 63, built in int64 (V -> 2V + 1, N times)
(define sir.ones N -> (sir.ones-h N 0))
(define sir.ones-h
  0 V -> V
  N V -> (sir.ones-h (- N 1) (k.add (k.add V V) 1)))

\\ ---- defn calls
(define sir.fn
  F [] -> (sir.err "unknown function" F)
  F [[fn F | R] | _] -> [fn F | R]
  F [_ | Fs] -> (sir.fn F Fs))
(define sir.call [fn F Sig | Cs] Vs -> (sir.clauses F Cs Vs))
(define sir.clauses
  F [] _ -> (sir.err "no clause of the defn matches" F)
  F [[clause [pats | Ps] B | G] | Cs] Vs ->
    (let Env (sir.match Ps Vs [])
      (if (and (cons? Env) (sir.guard G (tail Env)))
          (sir.ev (tail Env) B)
          (sir.clauses F Cs Vs))))
(define sir.guard
  [] _ -> true
  [[where G]] Env -> (sir.bool (sir.ev Env G)))
\\ -> [ok | Env] or fail
(define sir.match
  [] [] Env -> [ok | Env]
  [P | Ps] [V | Vs] Env -> (let E2 (sir.pat P V Env) (if (cons? E2) (sir.match Ps Vs (tail E2)) fail))
  _ _ _ -> fail)
(define sir.pat
  P _ Env -> [ok | Env] where (= P _)
  P V Env -> [ok | [[P V] | Env]] where (variable? P)
  P V Env -> (if (k.eq P V) [ok | Env] fail) where (integer? P)
  true V Env -> (if (= V true) [ok | Env] fail)
  false V Env -> (if (= V false) [ok | Env] fail)
  [ctor none] [none] Env -> [ok | Env]
  [ctor some P] [some V] Env -> (sir.pat P V Env)
  [ctor _ | _] _ _ -> fail
  P _ _ -> (sir.err "unsupported pattern" P))

\\ ---- L0: frames in, frames out
(define sir.l0-run N In Out ->
  (let M (sir.machine N)
       Frames (sir.read-frames In)
       S (open Out out)
       K (sir.write-frames M Frames S 0)
       _ (close S)
    (do (pr (cn "L0 " (cn (str N) (cn " frames=" (str K)))) (stoutput)) (nl) K)))
(define sir.write-frames
  _ [] _ K -> K
  M [F | Fs] S K -> (do (pr (sir.frame M F) S) (pr (n->string 10) S) (sir.write-frames M Fs S (+ K 1))))
\\ a frame that fails (a token that is not a decimal int64, an overflow, an index out of range) is
\\ written as one "ERROR ..." line, so the comparison names the first failing frame
(define sir.frame M F ->
  (trap-error (sir.line (sir.step M (map (/. T (sir.token T)) F)))
              (/. E (cn "ERROR " (sir.one-line (error-to-string E))))))
(define sir.one-line S -> (sir.implode (map (/. C (if (= C (n->string 10)) " " C)) (explode S))))
(define sir.implode
  [] -> ""
  [C | Cs] -> (cn C (sir.implode Cs)))
(define sir.line
  [W] -> (k.to-string W)
  [W | Ws] -> (cn (k.to-string W) (cn " " (sir.line Ws))))

\\ bytes -> lines of decimal-string tokens; each becomes an int64 by sir.token (never the Shen number reader)
(define sir.read-frames Path -> (sir.lines (read-file-as-bytelist Path) [] [] []))
(define sir.lines
  [] [] [] Ls -> (reverse Ls)
  [] Tok Line Ls -> (reverse [(reverse (sir.push Tok Line)) | Ls])
  [10 | Bs] Tok Line Ls -> (sir.lines Bs [] [] [(reverse (sir.push Tok Line)) | Ls])
  [32 | Bs] Tok Line Ls -> (sir.lines Bs [] (sir.push Tok Line) Ls)
  [B | Bs] Tok Line Ls -> (sir.lines Bs [B | Tok] Line Ls))
(define sir.push
  [] Line -> Line
  Tok Line -> [(sir.string (reverse Tok)) | Line])
(define sir.string
  [] -> ""
  [B | Bs] -> (cn (n->string B) (sir.string Bs)))
(define sir.token S -> (k.i64-of-string S))

\\ ---- L1 (G2S-05b): typed machines, typed frames in, typed frames out
\\ Typed values: an int (and a date's day number, a timestamp's microseconds) as int64; an enum as
\\ its label; an option as [none] / [some V]; a record as [rec [F V] ...]. Tokens (compiler/lang/
\\ l1-kstep.rkt writes and prints the same): an int-like value in decimal, an enum as its label, an
\\ option as none / some + payload, a record as its fields in declaration order; an enum-open selector
\\ is a label or a decimal code. Type-directed both ways, from the module's (type N D) forms.
\\ Meaning (the K-IR D-conc reading, kir-interp.rkt k-step and kir-sig's reject frame):
\\   dispatch  a label selects the transition of that name; a code, the transition with that 0-based
\\             source index; none -> reject
\\   fire      guard true -> state updated, tag = index, each (out (F e)) evaluated, each slot port op's
\\             (slots (P OP e ...)) evaluated and padded with none to max-per-step
\\   reject    state unchanged, tag = (reject n), an output its (reject-values (F v)) or its canonical
\\             (all-minimum) value, every slot none
\\
\\   (g2s.sir-begin) -l MODULE (sir.l1-run MACHINE "IN" "OUT") -> prints "L1 MACHINE frames=N"

\\ a type to its definition: named types resolved, (newtype T) to T, i64 to (int 64 signed)
(define sir.tdef
  i64 -> [int 64 signed]
  [newtype T] -> (sir.tdef T)
  T -> (sir.tdef (sir.type-def T (value sir.types))) where (symbol? T)
  T -> T)

\\ machine: [Fields SelName SelDef Inputs Reject Outs RejectValues SlotOps Transitions]
\\   Fields [[F Def Len] ...], Inputs/Outs [[N Def] ...], SlotOps [[Port Op Def M] ...] (Def: option of the op's in)
(define sir.tmachine N ->
  (let Fs (sir.module-forms)
       _ (set sir.fns (sir.heads fn Fs))
       _ (set sir.types (sir.heads type Fs))
       Ports (sir.heads port Fs)
       Cls (sir.find-machine N Fs)
       Sel (tail (sir.one selector Cls fail))
    [(map (/. F (sir.tfield F)) (tail (sir.one state Cls fail)))
     (head Sel) (sir.tdef (head (tail Sel)))
     (map (/. P [(head P) (sir.tdef (head (tail P)))]) (tail (sir.one input Cls [input])))
     (sir.lit (head (tail (sir.one reject Cls fail))))
     (map (/. P [(head P) (sir.tdef (head (tail P)))]) (tail (sir.one outputs Cls [outputs])))
     (tail (sir.one reject-values Cls [reject-values]))
     (sir.slot-ops (tail (sir.one ports Cls [ports])) Ports)
     (sir.heads transition Cls)]))
(define sir.tfield
  [F [array T N] | _] -> [F (sir.tdef T) N] where (and (symbol? F) (and (integer? N) (> N 0)))
  X -> (sir.err "bad state field" X))
(define sir.slot-ops
  [] _ -> []
  [P | Ps] Ports -> (append (sir.port-slots P (tail (tail (sir.port-named P Ports)))) (sir.slot-ops Ps Ports)))
(define sir.port-named
  P [] -> (sir.err "no port" P)
  P [[port P | Cs] | _] -> [port P | Cs]
  P [_ | Ports] -> (sir.port-named P Ports))
(define sir.port-slots
  _ [] -> []
  P [[op Op [in T] _ [max-per-step M]] | Cs] -> [[P Op [option T] M] | (sir.port-slots P Cs)]
  P [_ | Cs] -> (sir.port-slots P Cs))

\\ ---- typed tokens -> values ([V | Rest])
(define sir.tread
  [int | _] [T | Ts] -> [(k.i64-of-string T) | Ts]
  [date] [T | Ts] -> [(k.i64-of-string T) | Ts]
  [timestamp _] [T | Ts] -> [(k.i64-of-string T) | Ts]
  [datetime _] [T | Ts] -> [(k.i64-of-string T) | Ts]
  [enum [storage _] [cases | Cs]] [T | Ts] -> [(sir.label T Cs) | Ts]
  [enum [cases | Cs]] [T | Ts] -> [(sir.label T Cs) | Ts]
  [enum-open | Ls] [T | Ts] -> [(sir.open-label T Ls) | Ts]
  [option _] ["none" | Ts] -> [[none] | Ts]
  [option U] ["some" | Ts] -> (sir.some-of (sir.tread (sir.tdef U) Ts))
  [record | Fs] Ts -> (sir.tread-rec Fs Ts [])
  D _ -> (sir.err "no typed reading (or no token) for" D))
(define sir.some-of [V | Ts] -> [[some V] | Ts])
(define sir.tread-rec
  [] Ts Acc -> [[rec | (reverse Acc)] | Ts]
  [[F T | _] | Fs] Ts Acc -> (let R (sir.tread (sir.tdef T) Ts) (sir.tread-rec Fs (tail R) [[F (head R)] | Acc])))
(define sir.label
  T [] -> (sir.err "not an enum label" T)
  T [[L | _] | Cs] -> (if (= (str L) T) L (sir.label T Cs)))
(define sir.open-label
  T [] -> (k.i64-of-string T)
  T [L | Ls] -> (if (= (str L) T) L (sir.open-label T Ls)))
(define sir.tread-n
  0 _ Ts -> [[] | Ts]
  N D Ts -> (let R (sir.tread D Ts) Rs (sir.tread-n (- N 1) D (tail R)) [[(head R) | (head Rs)] | (tail Rs)]))

\\ ---- values -> typed tokens
(define sir.tprint
  [int | _] V -> [(k.to-string V)]
  [date] V -> [(k.to-string V)]
  [timestamp _] V -> [(k.to-string V)]
  [datetime _] V -> [(k.to-string V)]
  [enum | _] V -> [(str V)]
  [option _] [none] -> ["none"]
  [option U] [some X] -> ["some" | (sir.tprint (sir.tdef U) X)]
  [record | Fs] V -> (sir.tprint-rec Fs V)
  D V -> (sir.err (cn "no typed printing for " (g2s.print-sir D)) V))
(define sir.tprint-rec
  [] _ -> []
  [[F T | _] | Fs] V -> (append (sir.tprint (sir.tdef T) (sir.rfield F V)) (sir.tprint-rec Fs V)))

\\ the canonical (all-minimum) value of a type, for a reject frame's outputs and slots
(define sir.canon
  [option _] -> [none]
  [int | Opts] -> (head (sir.int-range [int | Opts]))
  [record | Fs] -> [rec | (map (/. F [(head F) (sir.canon (sir.tdef (head (tail F))))]) Fs)]
  D -> (sir.err "no canonical value for" D))

\\ ---- one typed step: a frame's tokens -> the output tokens
(define sir.tstep M Toks ->
  (let Fields (head M)
       Rest (tail M)
       St (sir.tread-state Fields Toks [])
       Sel (sir.tread (head (tail Rest)) (tail St))
       Ins (sir.tread-ins (head (tail (tail Rest))) (tail Sel) [])
       _ (if (= (tail Ins) []) ok (sir.err "frame length: tokens left" (tail Ins)))
       Env (append (sir.zip-cells Fields (head St)) [[(head Rest) (head Sel)] | (head Ins)])
       Ts (sir.nth9 9 M)
    (sir.tdispatch M Env (sir.sel-index (head Sel) Ts 0) 0 Ts)))
(define sir.nth9
  1 [X | _] -> X
  N [_ | Xs] -> (sir.nth9 (- N 1) Xs))
(define sir.tread-state
  [] Ts Acc -> [(reverse Acc) | Ts]
  [[_ D N] | Fs] Ts Acc -> (let R (sir.tread-n N D Ts) (sir.tread-state Fs (tail R) [(head R) | Acc])))
(define sir.tread-ins
  [] Ts Acc -> [(reverse Acc) | Ts]
  [[I D] | Is] Ts Acc -> (let R (sir.tread D Ts) (sir.tread-ins Is (tail R) [[I (head R)] | Acc])))
(define sir.zip-cells
  [] [] -> []
  [[F _ _] | Fs] [Cs | Css] -> [[F Cs] | (sir.zip-cells Fs Css)])
\\ a label -> its transition's source index (none: -1); a code is the index itself
(define sir.sel-index
  V _ _ -> V where (integer? V)
  V [] _ -> -1
  V [[transition V | _] | _] I -> I
  V [_ | Ts] I -> (sir.sel-index V Ts (+ I 1)))
(define sir.tdispatch
  M Env _ _ [] -> (sir.treject M Env)
  M Env E I [T | Ts] -> (sir.tfire M Env I T) where (k.eq E I)
  M Env E I [_ | Ts] -> (sir.tdispatch M Env E (+ I 1) Ts))
(define sir.tfire M Env I [transition _ | Cls] ->
  (if (sir.bool (sir.ev Env (head (tail (sir.one guard Cls fail)))))
      (let Ups (tail (sir.one update Cls [update]))
           Outs (tail (sir.one out Cls [out]))
           Slots (tail (sir.one slots Cls [slots]))
        (append (sir.tcells (head M) Ups Env)
                [(k.to-string I)]
                (sir.tout-vals (sir.nth9 6 M) Outs Env)
                (sir.tslot-vals (sir.nth9 8 M) Slots Env)))
      (sir.treject M Env)))
(define sir.treject M Env ->
  (append (sir.tcells (head M) [] Env)
          [(k.to-string (sir.nth9 5 M))]
          (sir.treject-outs (sir.nth9 6 M) (sir.nth9 7 M))
          (sir.treject-slots (sir.nth9 8 M))))
(define sir.tcells
  [] _ _ -> []
  [[F D N] | Fs] Ups Env -> (append (sir.tprint-all D (sir.new-field F N (sir.up F Ups) Env)) (sir.tcells Fs Ups Env)))
(define sir.tprint-all
  _ [] -> []
  D [V | Vs] -> (append (sir.tprint D V) (sir.tprint-all D Vs)))
(define sir.tout-vals
  [] [] _ -> []
  [[F D] | Os] [[F E] | Es] Env -> (append (sir.tprint D (sir.ev Env E)) (sir.tout-vals Os Es Env))
  Os Es _ -> (sir.err "out does not match outputs" Es))
(define sir.tslot-vals
  [] _ _ -> []
  [[P Op D M] | Ss] Slots Env -> (append (sir.tprint-all D (sir.pad M (map (/. E (sir.ev Env E)) (sir.slot-es P Op Slots))))
                                         (sir.tslot-vals Ss Slots Env)))
\\ the row's (slots (P OP e ...)) expressions of one port op; none given: no slot used
(define sir.slot-es
  _ _ [] -> []
  P Op [[P Op | Es] | _] -> Es
  P Op [_ | Ss] -> (sir.slot-es P Op Ss))
(define sir.pad
  M Vs -> (sir.pad-h (- M (length Vs)) (reverse Vs)) where (>= M (length Vs))
  _ Vs -> (sir.err "more slots than max-per-step" Vs))
(define sir.pad-h
  0 Acc -> (reverse Acc)
  K Acc -> (sir.pad-h (- K 1) [[none] | Acc]))
(define sir.treject-outs
  [] _ -> []
  [[F D] | Os] Rvs -> (append (sir.tprint D (sir.reject-value F D Rvs)) (sir.treject-outs Os Rvs)))
(define sir.reject-value
  _ D [] -> (sir.canon D)
  F _ [[F V] | _] -> (sir.lit V)
  F D [_ | Rvs] -> (sir.reject-value F D Rvs))
(define sir.treject-slots
  [] -> []
  [[_ _ D M] | Ss] -> (append (sir.tprint-all D (sir.pad M [])) (sir.treject-slots Ss)))

(define sir.l1-run N In Out ->
  (let M (sir.tmachine N)
       Frames (sir.read-frames In)
       S (open Out out)
       K (sir.write-tframes M Frames S 0)
       _ (close S)
    (do (pr (cn "L1 " (cn (str N) (cn " frames=" (str K)))) (stoutput)) (nl) K)))
(define sir.write-tframes
  _ [] _ K -> K
  M [F | Fs] S K -> (do (pr (sir.tframe M F) S) (pr (n->string 10) S) (sir.write-tframes M Fs S (+ K 1))))
(define sir.tframe M F ->
  (trap-error (sir.words (sir.tstep M F))
              (/. E (cn "ERROR " (sir.one-line (error-to-string E))))))
(define sir.words
  [W] -> W
  [W | Ws] -> (cn W (cn " " (sir.words Ws))))
