\\ G2S S-IR reader, Shen side (G2S-04a; G2S-DESIGN §2.3 G-READ; G2S-DAG row G2S-04a).
\\ tcb-report class: checked. Differential: G-READ, compiler/lang/g2s-kx.rkt --suite gread: every
\\ synthetic module is read by this file and by compiler/lang/dsl-read.rkt, and the printed S-IR must
\\ be byte-identical. Mutant: checks/mutants/RD-2.patch (enum cases in another order).
\\
\\ The Shen reader reads the module bytes; a source-form handler (kernel 43.7 reader.shen,
\\ shen.register-source-form) receives each top-level form whose head is a `top` row of the construct
\\ table before any macro walks it, so the form is the reader's tree (brackets as cons forms,
\\ { } as symbols). The rules below are the ones dsl-read.rkt states in its header (R1-R6); the
\\ canonical printing (R6) is printer.shen's g2s.print-sir.
\\   R1 (syntax (N P ...) B) defines template N for the forms after it and prints nothing.
\\   R2 an op form: a list (N A ...) whose head is a template defined before the op is replaced by B
\\      with each P replaced by its A (forms.shen's g2s.subst, the substitution the typing leg runs),
\\      outermost first, and the result is rescanned. A template use in any other form (except
\\      defn and deviation), or before its definition, wrong arity, depth > 32 or a duplicate
\\      template is an error.
\\   R3 deviation forms are printed as written (K11: replace targets match the op as written).
\\   R4 (defn N { T1 --> ... --> R } clause ...) -> (fn N (sig (args T1 ...) R) (clause (pats P ...) B) ...),
\\      a guard gives (clause (pats ...) B (where G)).
\\   R5 (type N (enum [(storage S)] C ...)) -> (type N (enum [(storage S)] (cases C ...))), in
\\      declaration order (mysql-enum order is the meaning, A9).
\\ Usage: load printer.shen, forms.shen (inactive: g2s.active stays false), this file and the
\\ generated props (g2s.sir-flat/-lets/-ctors/-tops), then (g2s.sir-begin) -l MODULE (g2s.sir-end): one "SIR <form>" line per S-IR form, then
\\ "SIR-END <count>".

(define g2s.sir-tops -> (trap-error (value g2s.sir-tops) (/. E [])))
(set g2s.sir-forms [])

(define g2s.sir-begin -> (do (set g2s.sir-forms []) (g2s.sir-register (g2s.sir-tops))))
(define g2s.sir-register
  [] -> done
  [H | Hs] -> (do (shen.register-source-form H (/. F (g2s.sir-keep F))) (g2s.sir-register Hs)))
(define g2s.sir-keep F -> (do (set g2s.sir-forms [F | (value g2s.sir-forms)]) []))

(define g2s.sir-end ->
  (let Fs (reverse (value g2s.sir-forms))
       Ts (g2s.sir-templates Fs 0 [])
       N (g2s.sir-emit Ts Fs 0 0)
    (do (pr (cn "SIR-END " (str N)) (stoutput)) (nl) done)))

\\ I: the form's index in the module; N: the S-IR forms printed so far
(define g2s.sir-emit
  _ [] _ N -> N
  Ts [F | Fs] I N -> (g2s.sir-emit Ts Fs (+ I 1) N) where (= (head F) syntax)
  Ts [F | Fs] I N -> (do (pr (cn "SIR " (g2s.print-sir (g2s.sir-form Ts I F))) (stoutput)) (nl)
                         (g2s.sir-emit Ts Fs (+ I 1) (+ N 1))))

(define g2s.sir-err S X -> (simple-error (cn "g2s.sir: " (cn S (cn " " (g2s.print-sir X))))))

\\ ---- R1: templates, as [N Ps B I] entries (I: the index of the syntax form)
(define g2s.sir-templates
  [] _ Ts -> (reverse Ts)
  [[syntax [N | Ps] B] | Fs] I Ts -> (if (cons? (g2s.sir-tmpl N Ts)) (g2s.sir-err "duplicate syntax" N)
                                       (g2s.sir-templates Fs (+ I 1) [[N Ps B I] | Ts]))
                                    where (symbol? N)
  [[syntax | X] | _] _ _ -> (g2s.sir-err "malformed syntax" [syntax | X])
  [_ | Fs] I Ts -> (g2s.sir-templates Fs (+ I 1) Ts))
(define g2s.sir-tmpl
  _ [] -> []
  N [[N Ps B I] | _] -> [Ps B I]
  N [_ | Ts] -> (g2s.sir-tmpl N Ts))

\\ ---- the per-form rules
(define g2s.sir-form
  Ts I [deviation | R] -> [deviation | R]
  Ts I [defn | R] -> (g2s.sir-defn [defn | R])
  Ts I [op | R] -> (g2s.sir-expand Ts I 0 [op | R])
  Ts I F -> (g2s.sir-shape (g2s.sir-no-use Ts F F)))

\\ ---- R2: template expansion (op forms only)
(define g2s.sir-expand
  _ _ D X -> (g2s.sir-err "template expansion deeper than 32 at" X) where (> D 32)
  Ts I D [H | As] -> (let T (g2s.sir-tmpl H Ts)
                       (if (cons? T)
                           (if (< (head (tail (tail T))) I)
                               (g2s.sir-expand Ts I (+ D 1) (g2s.sir-inst T As [H | As]))
                               (g2s.sir-err "template used before its definition" [H | As]))
                           (map (/. A (g2s.sir-expand Ts I D A)) [H | As])))
  _ _ _ X -> X)
(define g2s.sir-inst
  [Ps B _] As U -> (g2s.subst (g2s.zip Ps As) B) where (= (length Ps) (length As))
  _ _ U -> (g2s.sir-err "template arity" U))
\\ a template use outside an op is an error (the typing leg expands statements of ops only)
(define g2s.sir-no-use
  Ts [H | As] F -> (if (cons? (g2s.sir-tmpl H Ts)) (g2s.sir-err "template used outside an op" F)
                     (do (map (/. A (g2s.sir-no-use Ts A F)) [H | As]) [H | As]))
  _ X _ -> X)

\\ ---- R5: enum cases as one node
(define g2s.sir-shape
  [type N [enum | Cs]] -> [type N (g2s.sir-enum Cs)]
  F -> F)
(define g2s.sir-enum
  [[storage S] | Cs] -> [enum [storage S] [cases | Cs]]
  Cs -> [enum [cases | Cs]])

\\ ---- R4: defn capture
(define g2s.sir-is? X S -> (and (symbol? X) (= X (intern S))))
(define g2s.sir-defn
  [defn N B | R] -> (let SR (g2s.sir-upto R [] [defn N B | R])
                         Ts (g2s.sir-arrows (head SR) [defn N B | R])
                         Args (reverse (tail (reverse Ts)))
                         Cs (g2s.sir-clauses (length Args) (head (tail SR)) [defn N B | R])
                      (if (cons? Cs) [fn N [sig [args | Args] (head (reverse Ts))] | Cs]
                          (g2s.sir-err "defn without clauses" N)))
                   where (and (symbol? N) (g2s.sir-is? B "{"))
  F -> (g2s.sir-err "malformed defn" F))
(define g2s.sir-upto
  [X | Xs] Acc _ -> [(reverse Acc) Xs] where (g2s.sir-is? X "}")
  [X | Xs] Acc F -> (g2s.sir-upto Xs [X | Acc] F)
  [] _ F -> (g2s.sir-err "defn signature without }" F))
\\ T1 --> T2 --> ... --> R  =>  [T1 T2 ... R]
(define g2s.sir-arrows
  [T] F -> [T] where (not (g2s.sir-is? T "-->"))
  [T A | Ts] F -> [T | (g2s.sir-arrows Ts F)] where (and (g2s.sir-is? A "-->") (not (g2s.sir-is? T "-->")))
  _ F -> (g2s.sir-err "malformed defn signature" F))
(define g2s.sir-clauses
  _ [] _ -> []
  K Toks F -> (let Ps (g2s.sir-pats K Toks F)
                   Rest (g2s.sir-after K Toks)
                (if (and (cons? Rest) (and (g2s.sir-is? (head Rest) "->") (cons? (tail Rest))))
                    (let B (head (tail Rest))
                         More (tail (tail Rest))
                      (if (and (cons? More) (and (g2s.sir-is? (head More) "where") (cons? (tail More))))
                          [[clause [pats | Ps] B [where (head (tail More))]]
                           | (g2s.sir-clauses K (tail (tail More)) F)]
                          [[clause [pats | Ps] B] | (g2s.sir-clauses K More F)]))
                    (g2s.sir-err "malformed defn clause" F))))
(define g2s.sir-pats
  0 _ _ -> []
  K [P | Ps] F -> [P | (g2s.sir-pats (- K 1) Ps F)]
                  where (not (or (g2s.sir-is? P "->") (or (g2s.sir-is? P "<-") (g2s.sir-is? P "where"))))
  _ _ F -> (g2s.sir-err "malformed defn patterns" F))
(define g2s.sir-after
  0 Toks -> Toks
  K [_ | Toks] -> (g2s.sir-after (- K 1) Toks))
