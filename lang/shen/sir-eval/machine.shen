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
  Env [eq A B] -> (k.eq (sir.ev Env A) (sir.ev Env B))
  Env [ne A B] -> (k.ne (sir.ev Env A) (sir.ev Env B))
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
