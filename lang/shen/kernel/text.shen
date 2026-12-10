\\ G2S text kernel (G2S-03; G2S-DESIGN §1.1; DSL-KERNEL K2 text, K5 formatter, K7 trim/blank?).
\\ tcb-report class: checked. Differential: compiler/lang/g2s-kx.rkt (each function against a
\\ Racket reference over the text corpus, byte for byte). Mutant: checks/mutants/TXT-1.patch
\\ (pad-left-nontrunc truncates, unlike PHP str_pad).
\\
\\ shen-jit strings are UTF-8 byte strings: (explode S) yields one unit string per byte.
\\ k.txt-attrs gives the collation-independent attributes of the codec word tuple
\\ [txt Key CharLen ByteLen TrailSp MaxCp] (DSL-KERNEL K2); the collation Key needs the collation
\\ tables (G2-22a) and is not computed here. PHP semantics: str_pad counts bytes; trim strips
\\ " \t\n\r\0\x0B" at both ends; Laravel blank() on a string is trim(S) === "".
\\ Loaded with (tc -); typed interface in the declare block at the end.

(define k.bytes S -> (map (/. C (string->n C)) (explode S)))

(define k.byte-len S -> (length (explode S)))
(define k.char-len S -> (k.count-lead (k.bytes S)))
(define k.count-lead [] -> 0
  [B | Bs] -> (k.count-lead Bs) where (and (>= B 128) (< B 192))
  [_ | Bs] -> (+ 1 (k.count-lead Bs)))

(define k.trail-sp S -> (k.count-sp (reverse (k.bytes S))))
(define k.count-sp [32 | Bs] -> (+ 1 (k.count-sp Bs))
  _ -> 0)

\\ maximum code point of a well-formed UTF-8 string (0 for "")
(define k.max-cp S -> (k.max-cp-h (k.bytes S) 0))
(define k.max-cp-h [] M -> M
  [B | Bs] M -> (k.max-cp-h Bs (k.max M B)) where (< B 128)
  [B C | Bs] M -> (k.max-cp-h Bs (k.max M (+ (* (- B 192) 64) (- C 128)))) where (< B 224)
  [B C D | Bs] M -> (k.max-cp-h Bs (k.max M (+ (* (- B 224) 4096) (+ (* (- C 128) 64) (- D 128))))) where (< B 240)
  [B C D E | Bs] M -> (k.max-cp-h Bs (k.max M (+ (* (- B 240) 262144) (+ (* (- C 128) 4096) (+ (* (- D 128) 64) (- E 128)))))))

(define k.max A B -> (if (> A B) A B))

(define k.txt-attrs S -> [(k.char-len S) (k.byte-len S) (k.trail-sp S) (k.max-cp S)])

(define k.concat A B -> (cn A B))
(define k.to-text V -> (k.to-string V))

\\ PHP str_pad($s, $n, $p, STR_PAD_LEFT): never truncates $s; the pad is cut to fit, by bytes
(define k.pad-left-nontrunc S N P ->
  (let L (k.byte-len S)
    (if (>= L N) S (cn (k.take-bytes (k.repeat-to P (- N L)) (- N L)) S))))
(define k.repeat-to P N -> P where (>= (k.byte-len P) N)
  P N -> (cn P (k.repeat-to P (- N (k.byte-len P)))))
(define k.take-bytes S N -> (k.implode (k.take (explode S) N)))
(define k.take _ 0 -> []
  [] _ -> []
  [X | Xs] N -> [X | (k.take Xs (- N 1))])
(define k.implode [] -> ""
  [C | Cs] -> (cn C (k.implode Cs)))

(define k.trim-byte? B -> (element? B [32 9 10 13 0 11]))
(define k.trim S -> (k.implode (reverse (k.drop-ws (reverse (k.drop-ws (explode S)))))))
(define k.drop-ws [C | Cs] -> (k.drop-ws Cs) where (k.trim-byte? (string->n C))
  Cs -> Cs)
(define k.blank? S -> (= (k.trim S) ""))

(declare k.concat [string --> [string --> string]])
(declare k.to-text [i64 --> string])
(declare k.pad-left-nontrunc [string --> [number --> [string --> string]]])
(declare k.trim [string --> string])
(declare k.blank? [string --> boolean])
