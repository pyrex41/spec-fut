\\ G2S canonical S-IR printer, Shen side (G2S-03; G2S-DESIGN §2.3; construct table canonical-sir).
\\ tcb-report class: checked. Differential: compiler/lang/g2s-kx.rkt prints every corpus form
\\ through this printer and compares the bytes with the Racket printer over sir-canonical
\\ (compiler/lang/g2s-table.rkt). Mutant: checks/mutants/PR-1.patch (and/or printed nested, the
\\ RD-7 shape). G-READ proper (both readers over whole modules) is G2S-04a.
\\
\\ Canonical form: flat n-ary and/or (Shen's reader hands them over nested, Critic C9), nested
\\ single-binding let, (ctor tag args ...) for constructor heads, decimal integers, text as
\\ (text cp ...) code points, single spaces, no trailing space. The flat, let and constructor
\\ heads come from the construct table (g2s.sir-flat, g2s.sir-lets, g2s.sir-ctors, generated into
\\ the props file by compiler/lang/g2s-decl.rkt); before that they default to the table's values.

(define g2s.sir-flat -> (trap-error (value g2s.sir-flat) (/. E [and or])))
(define g2s.sir-lets -> (trap-error (value g2s.sir-lets) (/. E [let])))
(define g2s.sir-ctors -> (trap-error (value g2s.sir-ctors) (/. E [none some])))

\\ Shen reads [some X] as (cons some (cons X [])); undo that before canonicalising
(define g2s.uncons
  [cons A B] -> (let T (g2s.uncons B) (if (or (cons? T) (= T [])) [(g2s.uncons A) | T] [cons (g2s.uncons A) T]))
  [X | Y] -> (map (/. E (g2s.uncons E)) [X | Y])
  X -> X)

(define g2s.canon-flat Op [] -> []
  Op [A | As] -> (let C (g2s.canon A)
                   (if (and (cons? C) (= (head C) Op)) (append (tail C) (g2s.canon-flat Op As))
                     [C | (g2s.canon-flat Op As)])))

(define g2s.canon
  X -> [ctor X] where (and (symbol? X) (element? X (g2s.sir-ctors)))
  [Op | As] -> [Op | (g2s.canon-flat Op As)] where (element? Op (g2s.sir-flat))
  [L X E Y F | More] -> (g2s.canon [L X E [L Y F | More]])
    where (and (element? L (g2s.sir-lets)) (and (cons? More) (= 1 (shen.mod (length More) 2))))
  [L | As] -> [L | (map (/. A (g2s.canon A)) As)] where (element? L (g2s.sir-lets))
  [C | As] -> [ctor C | (map (/. A (g2s.canon A)) As)] where (element? C (g2s.sir-ctors))
  [ctor C | As] -> [ctor C | (map (/. A (g2s.canon A)) As)]
  [X | Y] -> (map (/. A (g2s.canon A)) [X | Y])
  X -> X)

(define g2s.print-sir F -> (g2s.pr (g2s.canon (g2s.uncons F))))

(define g2s.pr
  [] -> "()"
  [X | Xs] -> (cn "(" (cn (g2s.pr-list [X | Xs]) ")"))
  S -> (g2s.pr (g2s.text-cps S)) where (string? S)
  X -> (str X))
(define g2s.pr-list [X] -> (g2s.pr X)
  [X | Xs] -> (cn (g2s.pr X) (cn " " (g2s.pr-list Xs))))

\\ UTF-8 bytes -> (text cp ...)
(define g2s.text-cps S -> [text | (g2s.cps (map (/. C (string->n C)) (explode S)))])
(define g2s.cps
  [] -> []
  [B | Bs] -> [B | (g2s.cps Bs)] where (< B 128)
  [B C | Bs] -> [(+ (* (- B 192) 64) (- C 128)) | (g2s.cps Bs)] where (< B 224)
  [B C D | Bs] -> [(+ (* (- B 224) 4096) (+ (* (- C 128) 64) (- D 128))) | (g2s.cps Bs)] where (< B 240)
  [B C D E | Bs] -> [(+ (* (- B 240) 262144) (+ (* (- C 128) 4096) (+ (* (- D 128) 64) (- E 128)))) | (g2s.cps Bs)])

\\ (g2s-print FORM): prints FORM's canonical S-IR on one line at read time (the differential)
(defmacro g2s-print-macro
  [g2s-print F] -> (do (pr (cn "SIR " (g2s.print-sir F)) (stoutput)) (nl) skip))
