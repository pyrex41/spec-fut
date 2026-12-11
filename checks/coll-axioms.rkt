#lang racket/base
;; coll-axioms (G2-22a; G2-DESIGN §3.3, Critic C8 and C20). Trusted (TCB-Q).
;;
;;   racket checks/coll-axioms.rkt      exit 0 = every axiom holds on every pinned table
;;
;; The Q-sym proofs hold for every key_c / le_c in a collation's class (compiler/q-coll.rkt).
;; They transfer to MySQL only if the CONCRETE instance (q-coll's Q-conc functions over the
;; pinned tables compiler/collation/<name>.tbl, extracted from MySQL by
;; checks/extract-collation.sh) satisfies those axioms. This module checks that, totally: every
;; table entry, through q-coll's own coll-key / coll-compare / coll-char-weight (not a second
;; implementation). Every failure prints "FAIL <collation> <axiom>: ..." and the run exits 1.
;;
;; Why per-character checks cover all strings (key kind `table`). Write W(c) for the one weight
;; unit of character c and Ws = W(U+0020). q-coll's key of x is W mapped over rtrim_sp(x), and
;; pad-compare is the lexicographic order of the W-unit lists with the shorter filled by Ws.
;;  - If every valid character has exactly one unit of the collation's width (axiom `width`),
;;    W is a function into one totally ordered set, so lexicographic pad-compare is a total
;;    preorder (reflexive, total, transitive) on all strings, and it equals MySQL's comparison of
;;    the concatenated WEIGHT_STRINGs with trailing-space padding.
;;  - Pad-compare equality of x, y is equality of their unit lists after dropping trailing Ws
;;    units. If U+0020 alone carries Ws (axiom `pad-unique`), dropping trailing Ws units is
;;    exactly rtrim_sp, so key_c(x) = key_c(y) <=> x, y compare equal: key consistency in both
;;    directions, and PAD (key_c(x) = key_c(rtrim_sp(x))) holds with rtrim removing U+0020 only.
;;  - `order` and `key-eq` then check, through q-coll, that single characters compare and key
;;    exactly as W says (all adjacent pairs of the W-sorted characters, plus 100,000 pairs drawn
;;    by a fixed LCG), and `pad` checks key_c(c ' ') = key_c(c) and c ' ' = c for every c.
;;  - `pad-compare` checks 'a' c against 'a' for every c: its sign is that of W(c) - Ws (MySQL
;;    pads; rtrim-compare would rank 'a' first whenever c is not a space).
;;  - `no-ctl`: every valid character above U+0020 weighs more than Ws, so on text without
;;    characters below U+0020 (the `no_ctl` domain, G2-DESIGN §1.3) rtrim-key ordering equals
;;    pad-compare (the PG/SQLite emulations rely on it).
;;  - `bin-identity` (_bin only): W(c) is the code point, so key_c is injective modulo rtrim_sp.
;; `ascii` kind (utf8mb4_unicode_ci, utf8mb4_0900_ai_ci): q-coll's ascii_lower key and order are
;; checked against the extracted weights over the whole `ascii` domain (all 95 x 95 pairs for keys,
;; all 62 x 62 ascii_alnum pairs for order), with one 2-byte unit per character (`width`).
;; Every table: the header names the collation and its server PAD_ATTRIBUTE, which must match
;; q-coll's class (`pad-attribute`, Critic C20), and the code points are exactly the expected
;; domain, with `invalid` exactly on the surrogates for the BMP tables (`domain`).
;; `anchors` restate the [V] facts of DIALECT-SEMANTICS §1.1/§1.2, so an identity or shuffled
;; table cannot pass.
(require racket/list racket/runtime-path "../compiler/q-coll.rkt")
(provide check-collation)

(define-runtime-path coll-dir "../compiler/collation")

(define failures 0)
(define (fail! name axiom fmt . args)
  (set! failures (add1 failures))
  (printf "FAIL ~a ~a: ~a\n" name axiom (apply format fmt args)))
(define (pass name axiom n) (printf "PASS ~a ~a (~a)\n" name axiom n))
(define (hex4 n) (string-upcase (let ([s (number->string n 16)]) (string-append (make-string (max 0 (- 4 (string-length s))) #\0) s))))
(define (be-int b) (for/fold ([n 0]) ([x (in-bytes b)]) (+ (* n 256) x)))
(define (sgn n) (cond [(< n 0) -1] [(> n 0) 1] [else 0]))

;; The expected domain of each table: (values code-points invalid-set).
(define (expected-domain c t)
  (case (coll-name c)
    [(latin1_swedish_ci) (values #f '())]
    [(utf8mb4_unicode_ci utf8mb4_0900_ai_ci) (values (range 0 #x80) '())]
    [else (values (range 0 #x10000) (range #xD800 #xE000))]))

;; check-collation: run every axiom for collation c on table t (already loaded by q-coll).
(define (check-collation c t)
  (define name (coll-name c))
  (define entries (coll-table-entries t))
  (define W (coll-table-lookup t))
  (define table? (eq? (coll-kind c) 'table))

  ;; header and class (C20)
  (define want-pad (if (coll-pad? c) "PAD SPACE" "NO PAD"))
  (if (and (string=? (coll-table-name t) (symbol->string name))
           (string=? (coll-table-pad-attribute t) want-pad))
      (pass name 'pad-attribute want-pad)
      (fail! name 'pad-attribute "table ~a says ~s, q-coll class needs ~s"
             (coll-table-name t) (coll-table-pad-attribute t) want-pad))

  ;; domain: exactly the expected code points; invalid exactly where expected
  (define-values (want-cps want-invalid) (expected-domain c t))
  (define cps (map car entries))
  (define invalid (for/list ([e entries] #:when (eq? (cdr e) 'invalid)) (car e)))
  (cond
    [want-cps
     (if (and (equal? cps want-cps) (equal? invalid want-invalid))
         (pass name 'domain (format "~a entries, ~a invalid" (length cps) (length invalid)))
         (fail! name 'domain "~a entries (want ~a), invalid ~a..~a (want ~a)"
                (length cps) (length want-cps) (and (pair? invalid) (hex4 (first invalid)))
                (and (pair? invalid) (hex4 (last invalid))) (length want-invalid)))]
    [else ; latin1: 256 distinct code points (one per byte), none invalid
     (if (and (= (length cps) 256) (null? invalid))
         (pass name 'domain "256 latin1 bytes, distinct code points")
         (fail! name 'domain "~a entries, ~a invalid" (length cps) (length invalid)))])

  ;; the characters q-coll keys: valid table entries, or the printable ascii domain
  (define keyed
    (if table?
        (for/list ([e entries] #:when (bytes? (cdr e))) (car e))
        (range #x20 #x7F)))
  (define (w cp) (hash-ref W cp #f))
  (define (ch cp) (integer->char cp))

  ;; width: one unit of the collation's width per keyed character (no expansion, no ignorable)
  (define unit (if table? (coll-width c) 2))
  (define bad-width (for/list ([cp keyed] #:unless (and (bytes? (w cp)) (= (bytes-length (w cp)) unit))) cp))
  (if (null? bad-width)
      (pass name 'width (format "~a characters x ~a bytes" (length keyed) unit))
      (fail! name 'width "~a characters without one ~a-byte unit, first U+~a = ~a"
             (length bad-width) unit (hex4 (first bad-width)) (w (first bad-width))))
  (define Ws (be-int (w #x20)))
  (define (Wn cp) (be-int (w cp)))

  ;; pad-unique: U+0020 alone carries the pad weight (PAD and NO PAD alike: TAB stays significant)
  (define dup (for/list ([cp keyed] #:when (and (not (= cp #x20)) (= (Wn cp) Ws))) cp))
  (if (null? dup)
      (pass name 'pad-unique (format "Ws=~a" (hex4 Ws)))
      (fail! name 'pad-unique "U+~a has the pad weight ~a (~a characters)" (hex4 (first dup)) (hex4 Ws) (length dup)))

  ;; no-ctl: every keyed character above U+0020 weighs more than the pad
  (define below (for/list ([cp keyed] #:when (and (> cp #x20) (<= (Wn cp) Ws))) cp))
  (if (null? below)
      (pass name 'no-ctl "every character above U+0020 weighs more than Ws")
      (fail! name 'no-ctl "U+~a weighs ~a <= Ws ~a (~a characters)" (hex4 (first below)) (hex4 (Wn (first below))) (hex4 Ws) (length below)))

  ;; bin-identity: W(c) = c
  (when (coll-bin? c)
    (define off (for/list ([cp keyed] #:unless (= (Wn cp) cp)) cp))
    (if (null? off)
        (pass name 'bin-identity (format "~a characters" (length keyed)))
        (fail! name 'bin-identity "U+~a weighs ~a" (hex4 (first off)) (hex4 (Wn (first off))))))

  (when (null? bad-width) ; the remaining axioms read W through q-coll
    ;; key: q-coll's key is exactly W, through coll-key / coll-char-weight
    (define key-off
      (for/list ([cp keyed]
                 #:unless (if table?
                              (and (equal? (coll-key name (string (ch cp))) (if (= cp #x20) #"" (w cp)))
                                   (equal? (coll-char-weight name (ch cp)) (w cp)))
                              #t))
        cp))
    (if (null? key-off)
        (pass name 'key (if table? "coll-key = table weight" "ascii kind: see key-eq"))
        (fail! name 'key "U+~a: coll-key ~a, table ~a" (hex4 (first key-off))
               (coll-key name (string (ch (first key-off)))) (w (first key-off))))

    ;; pad / no-pad: a trailing U+0020 changes neither key nor order under PAD; it changes the key under NO PAD
    (define orderable (if table? keyed (filter (lambda (cp) (ascii-alnum-cp? cp)) keyed)))
    (define pad-off
      (for/list ([cp keyed]
                 #:unless
                 (let ([s (string (ch cp))] [s+ (string (ch cp) #\space)])
                   (if (coll-pad? c)
                       (and (equal? (coll-key name s+) (coll-key name s))
                            (or (not (memv cp orderable)) (= (coll-compare name s+ s) 0)))
                       (not (equal? (coll-key name s+) (coll-key name s))))))
        cp))
    (if (null? pad-off)
        (pass name (if (coll-pad? c) 'pad 'no-pad) (format "~a characters" (length keyed)))
        (fail! name (if (coll-pad? c) 'pad 'no-pad) "U+~a followed by U+0020" (hex4 (first pad-off))))

    ;; key-eq: key equality of single characters <=> equal weights
    (define sorted (sort keyed < #:key Wn))
    (define (key-ok? a b) (eq? (equal? (coll-key name (string (ch a))) (coll-key name (string (ch b))))
                               (= (Wn a) (Wn b))))
    (define (order-ok? a b) (and (= (coll-compare name (string (ch a)) (string (ch b))) (sgn (- (Wn a) (Wn b))))
                                 (= (coll-compare name (string (ch b)) (string (ch a))) (sgn (- (Wn b) (Wn a))))))
    (define (pairs xs)
      (if table?
          ;; adjacent pairs of the W-sorted characters, plus 100,000 LCG pairs
          (append (for/list ([a xs] [b (if (null? xs) '() (cdr xs))]) (cons a b))
                  (let ([v (list->vector xs)])
                    (if (zero? (vector-length v)) '()
                        (for/list ([i (in-range 100000)])
                          (define r1 (modulo (+ (* 6364136223846793005 (+ i 1)) 1442695040888963407) (expt 2 64)))
                          (define r2 (modulo (+ (* 6364136223846793005 r1) 1442695040888963407) (expt 2 64)))
                          (cons (vector-ref v (modulo (quotient r1 65536) (vector-length v)))
                                (vector-ref v (modulo (quotient r2 65536) (vector-length v))))))))
          (for*/list ([a xs] [b xs]) (cons a b))))
    (define key-bad (for/list ([p (pairs (if table? sorted keyed))] #:unless (key-ok? (car p) (cdr p))) p))
    (if (null? key-bad)
        (pass name 'key-eq (format "~a pairs" (length (pairs (if table? sorted keyed)))))
        (fail! name 'key-eq "U+~a vs U+~a" (hex4 (car (first key-bad))) (hex4 (cdr (first key-bad)))))

    ;; order: pad-compare of single characters = the order of their weights (total preorder)
    (define osorted (sort orderable < #:key Wn))
    (define order-bad (for/list ([p (pairs osorted)] #:unless (order-ok? (car p) (cdr p))) p))
    (if (null? order-bad)
        (pass name 'order (format "~a pairs" (length (pairs osorted))))
        (fail! name 'order "U+~a vs U+~a" (hex4 (car (first order-bad))) (hex4 (cdr (first order-bad)))))

    ;; pad-compare: 'a' c vs 'a' has the sign of W(c) - Ws (table kind)
    (when table?
      (define pc-bad
        (for/list ([cp keyed] #:unless (= (coll-compare name (string #\a (ch cp)) "a") (sgn (- (Wn cp) Ws)))) cp))
      (if (null? pc-bad)
          (pass name 'pad-compare (format "~a characters" (length keyed)))
          (fail! name 'pad-compare "'a' U+~a vs 'a': ~a, weights say ~a" (hex4 (first pc-bad))
                 (coll-compare name (string #\a (ch (first pc-bad))) "a") (sgn (- (Wn (first pc-bad)) Ws)))))))

(define (ascii-alnum-cp? cp)
  (or (<= 48 cp 57) (<= 65 cp 90) (<= 97 cp 122)))

;; anchors: [V] facts of DIALECT-SEMANTICS §1.1/§1.2 (mysql.out), as (collation a b relation).
(define anchors
  '((utf8mb3_general_ci "a" "A" =) (utf8mb3_general_ci "a" "á" =) (utf8mb3_general_ci "s" "ß" =)
    (utf8mb3_general_ci "ss" "ß" !=) (utf8mb3_general_ci "ae" "æ" !=)
    (utf8mb3_general_ci "a" "a\t" !=) (utf8mb3_general_ci "a" "a " =) (utf8mb3_general_ci "a\t" "a" <)
    (utf8mb3_general_ci "ü" "y" <) (utf8mb3_general_ci "Z" "y" >)
    (latin1_swedish_ci "y" "ü" =) (latin1_swedish_ci "a" "å" !=) (latin1_swedish_ci "ä" "Z" >)
    (latin1_swedish_ci "u" "ü" !=) (latin1_swedish_ci "a" "á" =)
    (utf8mb3_bin "a" "A" !=) (utf8mb3_bin "a" "a " =) (utf8mb3_bin "Z" "a" <)
    (utf8mb4_bin "a" "A" !=) (utf8mb4_bin "a" "a " =) (utf8mb4_bin "á" "a" >)
    (utf8mb4_unicode_ci "ABC" "abc" =) (utf8mb4_unicode_ci "x" "x " =)
    (utf8mb4_0900_ai_ci "ABC" "abc" =) (utf8mb4_0900_ai_ci "x" "x " !=)))

(define (check-anchors)
  (for ([a anchors])
    (define-values (n x y rel) (apply values a))
    (define ok
      (case rel
        [(=) (and (coll-key=? n x y) (or (not (orderable? n x y)) (= (coll-compare n x y) 0)))]
        [(!=) (not (coll-key=? n x y))]
        [(<) (= (coll-compare n x y) -1)]
        [(>) (= (coll-compare n x y) 1)]))
    (if ok
        (pass n 'anchor (format "~s ~a ~s" x rel y))
        (fail! n 'anchor "~s ~a ~s does not hold" x rel y))))
(define (orderable? n x y)
  (or (eq? (coll-kind (coll-named n)) 'table)
      (for/and ([s (list x y)]) (for/and ([ch (in-string (rtrim-sp s))]) (ascii-alnum-cp? (char->integer ch))))))

(module+ main
  ;; The pinned directory holds exactly one table per named collation.
  (define files (sort (for/list ([p (directory-list coll-dir)] #:when (regexp-match? #rx"[.]tbl$" (path->string p)))
                        (path->string p))
                      string<?))
  (define want (sort (for/list ([n collation-names]) (format "~a.tbl" n)) string<?))
  (unless (equal? files want)
    (fail! 'compiler/collation 'tables "files ~a, want ~a" files want))
  (for ([n collation-names])
    (define c (coll-named n))
    (check-collation c (load-coll-table (build-path coll-dir (format "~a.tbl" n)))))
  (check-anchors)
  (cond
    [(zero? failures) (printf "PASS coll-axioms: ~a collations, ~a anchors\n" (length collation-names) (length anchors))]
    [else (printf "FAIL coll-axioms: ~a failure(s)\n" failures) (exit 1)]))
