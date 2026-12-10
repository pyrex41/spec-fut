\\ G2S int64 kernel (G2S-03; G2S-DESIGN §1.1, §1.3, §3; DSL-KERNEL K0, K7).
\\ tcb-report class: checked. Differential: compiler/lang/g2s-kx.rkt (limb tests against Racket
\\ exact integers on decimal-string tokens, including 2^63-1, 2^63-1-50, -2^63, the T-RANGE
\\ bounds +-1 and the lint edge +-(2^61-1), +-2^61). Mutant: checks/mutants/SM-0.patch (raw +).
\\
\\ Representation (canonical, so structural = is value equality):
\\   small  a Shen integer v with |v| <= 2^61-1 (the lint bound; shen-jit fixnums are exact there)
\\   big    [k.i64 H L], value H*2^32+L, H in [-2^31, 2^31), L in [0, 2^32), and |value| >= 2^61
\\ No code path forms a Shen number outside +-(2^61-1): limb arithmetic stays below 2^34, and a
\\ result is rebuilt as a small integer only when it lies inside the lint bound. An int64 overflow
\\ is the typed error "g2s.range". Decimal strings are read by k.i64-of-string, never by the Shen
\\ reader (G2S-DESIGN §1.2: 9223372036854775807 reads as a float with integer? true).
\\ Loaded with (tc -); the typed interface is the declare block at the end, used by (tc +) modules.

(define k.lint-bound -> 2305843009213693951)
(define k.b32 -> 4294967296)

(define k.range-error W -> (simple-error (cn "g2s.range: int64 overflow in " W)))

(define k.small? X -> (and (integer? X) (and (>= X -2305843009213693951) (<= X 2305843009213693951))))

(define k.pow2 0 -> 1
  N -> (let H (k.pow2 (- N 1)) (+ H H)))

\\ split a small N >= 0 into [H L] with N = H*2^32 + L
(define k.split N -> (k.split-h N 28 0))
(define k.split-h N -1 H -> [H N]
  N K H -> (let P (k.pow2 (+ 32 K))
             (if (>= N P) (k.split-h (- N P) (- K 1) (+ H (k.pow2 K))) (k.split-h N (- K 1) H))))

(define k.limbs
  [k.i64 H L] -> [H L]
  N -> (k.split N) where (>= N 0)
  N -> (k.neg-limbs (k.split (- 0 N))))

(define k.neg-limbs
  [H 0] -> [(- 0 H) 0]
  [H L] -> [(- (- 0 H) 1) (- (k.b32) L)])

\\ rebuild the canonical value from limbs (H already range-checked)
(define k.norm H L -> (+ (* H (k.b32)) L) where (and (>= H 0) (< H 536870912))
             H L -> (+ (* (+ H 1) (k.b32)) (- L (k.b32))) where (and (< H 0) (or (> H -536870912) (and (= H -536870912) (> L 0))))
             H L -> [k.i64 H L])

(define k.check-h W H -> (if (or (< H -2147483648) (> H 2147483647)) (k.range-error W) H))

(define k.add X Y -> (k.add-limbs (k.limbs X) (k.limbs Y)))
(define k.add-limbs [H1 L1] [H2 L2] ->
  (let L (+ L1 L2)
       C (if (>= L (k.b32)) 1 0)
       LL (if (= C 1) (- L (k.b32)) L)
       H (k.check-h "add" (+ H1 (+ H2 C)))
    (k.norm H LL)))

(define k.sub X Y -> (k.sub-limbs (k.limbs X) (k.limbs Y)))
(define k.sub-limbs [H1 L1] [H2 L2] ->
  (let L (- L1 L2)
       B (if (< L 0) 1 0)
       LL (if (= B 1) (+ L (k.b32)) L)
       H (k.check-h "sub" (- H1 (+ H2 B)))
    (k.norm H LL)))

\\ -1, 0, 1
(define k.cmp X Y -> (k.cmp-limbs (k.limbs X) (k.limbs Y)))
(define k.cmp-limbs [H1 L1] [H2 L2] ->
  (if (< H1 H2) -1 (if (> H1 H2) 1 (if (< L1 L2) -1 (if (> L1 L2) 1 0)))))

(define k.eq X Y -> (= (k.cmp X Y) 0))
(define k.ne X Y -> (not (k.eq X Y)))
(define k.le X Y -> (<= (k.cmp X Y) 0))
(define k.lt X Y -> (< (k.cmp X Y) 0))
(define k.ge X Y -> (>= (k.cmp X Y) 0))
(define k.gt X Y -> (> (k.cmp X Y) 0))
(define k.min2 X Y -> (if (k.le X Y) X Y))
(define k.max2 X Y -> (if (k.le X Y) Y X))

\\ The canonical T-RANGE guard (G2S-DESIGN §1.3): Lo and Hi are literal small integers.
(define k.in? X Lo Hi -> (and (k.ge X Lo) (k.le X Hi)))

\\ Side condition of the literal rules (values.shen): X is an integer literal token in [Lo, Hi].
(define k.lit-in? X Lo Hi -> (and (integer? X) (and (>= X Lo) (<= X Hi))))

\\ ---- decimal strings (the only way a value beyond the lint bound enters)
(define k.digit "0" -> 0 "1" -> 1 "2" -> 2 "3" -> 3 "4" -> 4 "5" -> 5 "6" -> 6 "7" -> 7 "8" -> 8 "9" -> 9
  C -> (simple-error (cn "g2s.i64: not a decimal digit: " C)))

(define k.mul10 V -> (let V2 (k.add V V) V4 (k.add V2 V2) V8 (k.add V4 V4) (k.add V8 V2)))

(define k.i64-of-string S -> (k.i64-of-chars (explode S)))
(define k.i64-of-chars
  [] -> (simple-error "g2s.i64: empty")
  ["-" "0" | _] -> (simple-error "g2s.i64: non-canonical")
  ["-" | Cs] -> (k.acc-digits Cs 0 -1) where (cons? Cs)
  ["0" C | _] -> (simple-error "g2s.i64: non-canonical")
  Cs -> (k.acc-digits Cs 0 1))
(define k.acc-digits
  [] V _ -> V
  [C | Cs] V 1 -> (k.acc-digits Cs (k.add (k.mul10 V) (k.digit C)) 1)
  [C | Cs] V -1 -> (k.acc-digits Cs (k.sub (k.mul10 V) (k.digit C)) -1))

(define i64 S -> (k.i64-of-string S))

\\ decimal rendering; big values print digit by digit from the non-positive side, so -2^63 is safe
(define k.to-string
  V -> (str V) where (integer? V)
  V -> (cn "-" (k.digits-neg V)) where (k.lt V 0)
  V -> (k.digits-neg (k.sub 0 V)))
(define k.pow10 0 -> 1
  N -> (k.mul10 (k.pow10 (- N 1))))
(define k.digits-neg V -> (k.digits-from V 18 ""))
(define k.digits-from V -1 Acc -> Acc
  V K Acc -> (let P (k.pow10 K) R (k.count-adds V P 0)
               (k.digits-from (head R) (- K 1)
                 (if (and (= Acc "") (= (head (tail R)) 0)) "" (cn Acc (str (head (tail R))))))))
(define k.count-adds V P D -> (let W (k.add V P) (if (k.le W 0) (k.count-adds W P (+ D 1)) [V D])))

(declare k.add [i64 --> [i64 --> i64]])
(declare k.sub [i64 --> [i64 --> i64]])
(declare k.eq [i64 --> [i64 --> boolean]])
(declare k.ne [i64 --> [i64 --> boolean]])
(declare k.le [i64 --> [i64 --> boolean]])
(declare k.lt [i64 --> [i64 --> boolean]])
(declare k.ge [i64 --> [i64 --> boolean]])
(declare k.gt [i64 --> [i64 --> boolean]])
(declare k.min2 [i64 --> [i64 --> i64]])
(declare k.max2 [i64 --> [i64 --> i64]])
(declare k.in? [i64 --> [number --> [number --> boolean]]])
(declare i64 [string --> i64])
(declare k.to-string [i64 --> string])
