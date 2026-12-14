#lang rosette
;; Collation core (G2-22a; G2-DESIGN §3.3 and §6.1, Critic C8 and C20). Trusted (TCB-Q).
;;
;; Two faces of one collation `c`, for the two Q-IR domains (q-dom.rkt):
;;
;;  Q-sym (proofs)  key_c, le_c and rtrim_sp are uninterpreted functions over the integer
;;                  encoding of text (make-coll-sym). The proofs hold for EVERY function in the
;;                  collation's class, given the axioms coll-ground-axioms instantiates on a
;;                  finite term set T (§6.1: ground instances only, no quantifier reaches Z3):
;;                    reflexivity, totality and transitivity of le_c; key consistency
;;                    key_c(x)=key_c(y) => le_c(x,y) & le_c(y,x); and the class axioms:
;;                    PAD     key_c(x) = key_c(rtrim_sp(x))   (rtrim_sp strips U+0020 only)
;;                    _bin    key_c(x) = key_c(y) => rtrim_sp(x) = rtrim_sp(y)
;;                    NO PAD  no rtrim axiom.
;;  Q-conc (oracle) the concrete key_c and le_c over strings, read from the weight tables
;;                  compiler/collation/<name>.tbl that checks/extract-collation.sh extracts from
;;                  MySQL with WEIGHT_STRING under S0 (hash-pinned by
;;                  checks/golden/collation.sha256):
;;                    coll-key      the weights of rtrim_sp(x) (PAD) as one byte string;
;;                    coll-compare  PAD-COMPARE: the shorter weight string is filled with the
;;                                  weight of U+0020 to equal length, then compared unit by
;;                                  unit. It is not rtrim-compare: under general_ci TAB weighs
;;                                  0009 < 0020, so 'a<TAB>' sorts BEFORE 'a' (MySQL ORDER BY).
;;
;; The axioms are checked against the concrete tables, through the functions below, by
;; checks/coll-axioms.rkt (trusted, total over every table entry; the `coll-axioms` check).
;;
;; Named collations (Critic C20: there is no `_bin` blanket). PAD SPACE: utf8mb3_general_ci,
;; utf8mb3_bin, utf8mb4_bin, latin1_swedish_ci, utf8mb4_unicode_ci. NO PAD: utf8mb4_0900_ai_ci.
;; utf8mb4_0900_bin (NO PAD) and `binary` are rejected as unmodelled; any other name is unknown.
;; Key kinds:
;;   table  a pinned table gives one fixed-width weight per character (no expansions, no
;;          ignorables: coll-axioms checks it). utf8mb4_bin is tabulated over the BMP only: a
;;          character above U+FFFF is outside the table domain and fails closed.
;;   ascii  utf8mb4_unicode_ci and utf8mb4_0900_ai_ci have no concrete table in G2 (§3.3).
;;          Their columns carry the `ascii` domain (U+0020..U+007E), where the key is
;;          ascii_lower(rtrim_sp(x)) (unicode_ci, PAD) or ascii_lower(x) (0900_ai_ci, NO PAD);
;;          ordering needs `ascii_alnum`. Their 128-entry tables are extracted only so that
;;          coll-axioms can check these formulas against MySQL's weights.
;; Any character outside the collation's domain raises an error (fail closed), never a guess.
(require racket/runtime-path)
(provide collation-names coll-named
         coll-name coll-pad? coll-bin? coll-kind coll-width coll-charset coll-class
         (struct-out coll-table) read-coll-table load-coll-table coll-table-for
         rtrim-sp coll-key coll-compare coll-le coll-key=? coll-char-weight coll-contains?
         coll-key/table coll-compare/table
         make-coll-sym coll-sym-coll coll-sym-key coll-sym-le coll-sym-rtrim coll-ground-axioms)

;; ---- named collations ------------------------------------------------------

;; name, class ('pad / 'no-pad), _bin?, key kind ('table / 'ascii), weight width in bytes, charset.
(struct coll (name class bin? kind width charset) #:transparent)

(define registry
  (list (coll 'utf8mb3_general_ci 'pad    #f 'table 2 'utf8mb3)
        (coll 'utf8mb3_bin        'pad    #t 'table 2 'utf8mb3)
        (coll 'utf8mb4_bin        'pad    #t 'table 3 'utf8mb4)
        (coll 'latin1_swedish_ci  'pad    #f 'table 1 'latin1)
        (coll 'utf8mb4_unicode_ci 'pad    #f 'ascii 2 'utf8mb4)
        (coll 'utf8mb4_0900_ai_ci 'no-pad #f 'ascii 2 'utf8mb4)))

(define collation-names (map coll-name registry))
(define unmodelled '(utf8mb4_0900_bin binary))

(define (coll-named name)
  (define n (if (string? name) (string->symbol name) name))
  (or (for/first ([c registry] #:when (eq? (coll-name c) n)) c)
      (if (memq n unmodelled)
          (error 'q-coll "collation ~a is unmodelled (NO PAD binary; Critic C20)" n)
          (error 'q-coll "unknown collation ~a" n))))

(define (coll-pad? c) (eq? (coll-class c) 'pad))

;; ---- tables ----------------------------------------------------------------

;; name (string), pad attribute (string, as the server reports it), domain label (string),
;; entries (list of (cons code-point weight) in file order), lookup (code point -> weight).
;; A weight is a byte string, 'invalid (not a character of the charset) or 'empty (ignorable).
(struct coll-table (name pad-attribute domain entries lookup) #:transparent)

(define (header in key)
  (define l (read-line in))
  (define p (string-append "# " key " "))
  (unless (and (string? l) (> (string-length l) (string-length p))
               (string=? (substring l 0 (string-length p)) p))
    (error 'q-coll "table header: expected `~a...`, got ~s" p l))
  (substring l (string-length p)))

(define (parse-weight s)
  (cond [(string=? s "invalid") 'invalid]
        [(string=? s "empty") 'empty]
        [(regexp-match? #px"^(?:[0-9A-F]{2})+$" s)
         (apply bytes (for/list ([i (in-range 0 (string-length s) 2)])
                        (string->number (substring s i (+ i 2)) 16)))]
        [else (error 'q-coll "bad weight ~s" s)]))

;; Strict reader: four header lines, then "XXXX <weight>" lines with strictly increasing code points.
(define (read-coll-table in)
  (define name (header in "collation"))
  (define pad (header in "pad_attribute"))
  (define domain (header in "domain"))
  (header in "line:")
  (define entries
    (let loop ([acc '()] [prev -1])
      (define l (read-line in))
      (cond
        [(eof-object? l) (reverse acc)]
        [else
         (define m (regexp-match #px"^([0-9A-F]{4}) (\\S+)$" l))
         (unless m (error 'q-coll "~a: bad table line ~s" name l))
         (define cp (string->number (cadr m) 16))
         (unless (> cp prev) (error 'q-coll "~a: code point ~a out of order" name (cadr m)))
         (loop (cons (cons cp (parse-weight (caddr m))) acc) cp)])))
  (coll-table name pad domain entries (for/hasheqv ([e entries]) (values (car e) (cdr e)))))

(define (load-coll-table path) (call-with-input-file path read-coll-table))

(define-runtime-path coll-dir "collation")
(define tables (make-hasheq))
;; The pinned table of collation c, read once.
(define (coll-table-for c)
  (hash-ref! tables (coll-name c)
             (lambda ()
               (define t (load-coll-table (build-path coll-dir (format "~a.tbl" (coll-name c)))))
               (unless (string=? (coll-table-name t) (symbol->string (coll-name c)))
                 (error 'q-coll "table for ~a names ~a" (coll-name c) (coll-table-name t)))
               t)))

;; ---- Q-conc: key_c and le_c ------------------------------------------------

;; Strip trailing U+0020 only (TAB and other spaces stay).
(define (rtrim-sp s)
  (let loop ([n (string-length s)])
    (if (and (> n 0) (char=? (string-ref s (sub1 n)) #\space))
        (loop (sub1 n))
        (substring s 0 n))))

(define (ascii-printable? ch) (char<=? #\space ch #\~))
(define (ascii-alnum? ch)
  (or (char<=? #\0 ch #\9) (char<=? #\A ch #\Z) (char<=? #\a ch #\z)))

;; One character's weight under c: a byte string of exactly (coll-width c) bytes.
(define (char-weight c t ch)
  (case (coll-kind c)
    [(table)
     (define w (hash-ref (coll-table-lookup t) (char->integer ch) #f))
     (unless (and (bytes? w) (= (bytes-length w) (coll-width c)))
       (error 'q-coll "~a: U+~a is outside the table domain (~a)"
              (coll-name c) (string-upcase (number->string (char->integer ch) 16)) (or w 'missing)))
     w]
    [(ascii)
     (unless (ascii-printable? ch)
       (error 'q-coll "~a: U+~a is outside the `ascii` domain (U+0020..U+007E)"
              (coll-name c) (string-upcase (number->string (char->integer ch) 16))))
     (bytes 0 (char->integer (char-downcase ch)))]))

(define (coll-char-weight name ch)
  (define c (coll-named name))
  (char-weight c (and (eq? (coll-kind c) 'table) (coll-table-for c)) ch))

;; key_c: the weights of rtrim_sp(x) under PAD, of x under NO PAD, as one byte string.
(define (coll-key/table c t s)
  (apply bytes-append
         (for/list ([ch (in-string (if (coll-pad? c) (rtrim-sp s) s))]) (char-weight c t ch))))

;; Weight units as integers (big-endian), for pad-compare.
(define (units c t s)
  (for/list ([ch (in-string s)])
    (for/fold ([n 0]) ([b (in-bytes (char-weight c t ch))]) (+ (* n 256) b))))

;; PAD-COMPARE: -1, 0 or 1. Under PAD the shorter unit list is filled with the weight of U+0020;
;; under NO PAD a proper prefix sorts first. `ascii` collations order only ascii_alnum text
;; (after rtrim_sp under PAD).
(define (coll-compare/table c t a b)
  (when (eq? (coll-kind c) 'ascii)
    (for ([s (list a b)])
      (unless (for/and ([ch (in-string (if (coll-pad? c) (rtrim-sp s) s))]) (ascii-alnum? ch))
        (error 'q-coll "~a: ordering ~s needs the `ascii_alnum` domain" (coll-name c) s))))
  (define pad (and (coll-pad? c) (car (units c t " "))))
  (let loop ([ua (units c t a)] [ub (units c t b)])
    (cond
      [(and (null? ua) (null? ub)) 0]
      [(and (null? ua) (not pad)) -1]
      [(and (null? ub) (not pad)) 1]
      [else
       (define x (if (null? ua) pad (car ua)))
       (define y (if (null? ub) pad (car ub)))
       (cond [(< x y) -1]
             [(> x y) 1]
             [else (loop (if (null? ua) ua (cdr ua)) (if (null? ub) ub (cdr ub)))])])))

(define (table-of c) (and (eq? (coll-kind c) 'table) (coll-table-for c)))
(define (coll-key name s)
  (define c (coll-named name))
  (coll-key/table c (table-of c) s))
(define (coll-compare name a b)
  (define c (coll-named name))
  (coll-compare/table c (table-of c) a b))
(define (coll-le name a b) (<= (coll-compare name a b) 0))
(define (coll-key=? name a b) (equal? (coll-key name a) (coll-key name b)))
;; contains_c (G2-26′; G2-DESIGN §3.8): x LIKE CONCAT('%', p, '%') under c, for p free of LIKE
;; metacharacters: some contiguous window of x's per-character weights equals p's weights, element by
;; element. LIKE never pads, so neither side is rtrimmed: this is NOT a substring of key_c ('abc' does
;; not contain 'c ', 'abc ' does). A `%`, `_` or `\` in p fails closed (wildcards are unmodelled; the
;; LR-09 refinement excludes them, q-rules like-param-refined). The empty p matches.
(define (coll-contains? name x p)
  (define c (coll-named name))
  (define t (table-of c))
  (for ([ch (in-string p)] #:when (memv ch '(#\% #\_ #\\)))
    (error 'q-coll "contains: LIKE metacharacter ~s in the pattern is unmodelled (LR-09)" ch))
  (define wx (for/vector ([ch (in-string x)]) (char-weight c t ch)))
  (define wp (for/list ([ch (in-string p)]) (char-weight c t ch)))
  (for/or ([i (in-range (add1 (- (vector-length wx) (length wp))))])
    (for/and ([w wp] [j (in-naturals i)]) (equal? w (vector-ref wx j)))))

;; ---- Q-sym: uninterpreted key_c, le_c, rtrim_sp plus ground axioms ----------

(struct coll-sym (coll key le rtrim))

(define (make-coll-sym name)
  (define c (coll-named name))
  (define-symbolic* key_c (~> integer? integer?))
  (define-symbolic* le_c (~> integer? integer? boolean?))
  (define-symbolic* rtrim_sp (~> integer? integer?))
  (coll-sym c key_c le_c rtrim_sp))

;; The ground axiom instances over the finite term list T (§6.1), as a list of Rosette booleans.
;; Its length is the instance count the obligation records (labelled bounded).
(define (coll-ground-axioms cs terms)
  (define c (coll-sym-coll cs))
  (define key (coll-sym-key cs))
  (define le (coll-sym-le cs))
  (define rt (coll-sym-rtrim cs))
  (append
   (for/list ([x terms]) (le x x))
   (for*/list ([x terms] [y terms]) (|| (le x y) (le y x)))
   (for*/list ([x terms] [y terms] [z terms]) (=> (&& (le x y) (le y z)) (le x z)))
   (for*/list ([x terms] [y terms]) (=> (= (key x) (key y)) (&& (le x y) (le y x))))
   (if (coll-pad? c) (for/list ([x terms]) (= (key x) (key (rt x)))) '())
   (if (coll-bin? c)
       (for*/list ([x terms] [y terms]) (=> (= (key x) (key y)) (= (rt x) (rt y))))
       '())))

(module+ test
  (require rackunit)
  (define (tbl s) (read-coll-table (open-input-string s)))
  ;; A synthetic PAD table: TAB 0009 < SPACE 0020 < A=a 0041 < B=b 0042; `c` invalid; `d` empty.
  (define t1 (tbl (string-append
                   "# collation utf8mb3_general_ci\n# pad_attribute PAD SPACE\n# domain test\n"
                   "# line: test\n0009 0009\n0020 0020\n0041 0041\n0042 0042\n"
                   "0061 0041\n0062 0042\n0063 invalid\n0064 empty\n")))
  (define gci (coll-named 'utf8mb3_general_ci))
  (define (k s) (coll-key/table gci t1 s))
  (define (cmp a b) (coll-compare/table gci t1 a b))

  ;; 1. rtrim_sp strips U+0020 only.
  (check-equal? (rtrim-sp "a\t  ") "a\t")
  (check-equal? (rtrim-sp "   ") "")
  ;; 2. PAD key: trailing spaces do not count, case folds by the table, TAB is significant.
  (check-equal? (k "a  ") (k "A"))
  (check-equal? (k "ab") (bytes 0 #x41 0 #x42))
  (check-not-equal? (k "a\t") (k "a"))
  ;; 3. pad-compare, not rtrim-compare: 'a<TAB>' < 'a' (0009 < pad 0020), 'ab' > 'a', 'a ' = 'A'.
  (check-equal? (cmp "a\t" "a") -1)
  (check-equal? (cmp "a" "a\t") 1)
  (check-equal? (cmp "ab" "a") 1)
  (check-equal? (cmp "a " "A") 0)
  (check-equal? (cmp "" "   ") 0)
  ;; 4. Characters outside the table (missing, invalid, ignorable) fail closed.
  (check-exn #rx"outside the table domain" (lambda () (k "x")))
  (check-exn #rx"outside the table domain" (lambda () (k "c")))
  (check-exn #rx"outside the table domain" (lambda () (k "d")))
  ;; 5. The strict reader rejects disorder, bad weights and a wrong header.
  (check-exn #rx"out of order"
             (lambda () (tbl "# collation x\n# pad_attribute PAD SPACE\n# domain d\n# line: l\n0041 41\n0040 40\n")))
  (check-exn #rx"bad weight"
             (lambda () (tbl "# collation x\n# pad_attribute PAD SPACE\n# domain d\n# line: l\n0041 4\n")))
  (check-exn #rx"table header" (lambda () (tbl "# collation x\n# domain d\n")))
  ;; 6. Named collations: five PAD, one NO PAD, _bin by name only; 0900_bin and binary rejected.
  (check-equal? (for/list ([n collation-names] #:when (coll-pad? (coll-named n))) n)
                '(utf8mb3_general_ci utf8mb3_bin utf8mb4_bin latin1_swedish_ci utf8mb4_unicode_ci))
  (check-false (coll-pad? (coll-named "utf8mb4_0900_ai_ci")))
  (check-equal? (for/list ([n collation-names] #:when (coll-bin? (coll-named n))) n)
                '(utf8mb3_bin utf8mb4_bin))
  (check-exn #rx"unmodelled" (lambda () (coll-named 'utf8mb4_0900_bin)))
  (check-exn #rx"unmodelled" (lambda () (coll-named "binary")))
  (check-exn #rx"unknown collation" (lambda () (coll-named 'utf8mb4_general_ci)))
  ;; 7. `ascii` keys: unicode_ci is ascii_lower(rtrim_sp(x)); 0900_ai_ci is ascii_lower(x).
  (check-true (coll-key=? 'utf8mb4_unicode_ci "ABC  " "abc"))
  (check-false (coll-key=? 'utf8mb4_0900_ai_ci "x " "x"))
  (check-true (coll-key=? 'utf8mb4_0900_ai_ci "X" "x"))
  (check-exn #rx"`ascii` domain" (lambda () (coll-key 'utf8mb4_unicode_ci "café")))
  (check-exn #rx"`ascii` domain" (lambda () (coll-key 'utf8mb4_unicode_ci "a\tb")))
  ;; 8. `ascii` ordering needs ascii_alnum; PAD vs NO PAD on a proper prefix.
  (check-equal? (coll-compare 'utf8mb4_unicode_ci "a1" "A2") -1)
  (check-equal? (coll-compare 'utf8mb4_unicode_ci "ab " "AB") 0)
  (check-equal? (coll-compare 'utf8mb4_0900_ai_ci "ab" "abc") -1)
  (check-exn #rx"ascii_alnum" (lambda () (coll-compare 'utf8mb4_unicode_ci "a-b" "a")))
  (check-exn #rx"ascii_alnum" (lambda () (coll-compare 'utf8mb4_0900_ai_ci "a " "a")))

  ;; 9. Q-sym: the ground axioms entail transitivity and key consistency on T, and the
  ;;    _bin class axiom; without it (general_ci) equal keys allow different rtrims.
  (define (entails? cs terms goal)
    (unsat? (solve (begin (for ([a (coll-ground-axioms cs terms)]) (assert a)) (assert (! goal))))))
  (define-symbolic x y z integer?)
  (define g (make-coll-sym 'utf8mb3_general_ci))
  (define gle (coll-sym-le g))
  (define gkey (coll-sym-key g))
  (check-true (entails? g (list x y z) (=> (&& (gle x y) (gle y z)) (gle x z))))
  (check-true (entails? g (list x y) (=> (= (gkey x) (gkey y)) (gle y x))))
  (check-true (entails? g (list x) (= (gkey x) (gkey ((coll-sym-rtrim g) x)))))
  (define bn (make-coll-sym 'utf8mb4_bin))
  (check-true (entails? bn (list x y)
                        (=> (= ((coll-sym-key bn) x) ((coll-sym-key bn) y))
                            (= ((coll-sym-rtrim bn) x) ((coll-sym-rtrim bn) y)))))
  (check-false (entails? g (list x y)
                         (=> (= (gkey x) (gkey y))
                             (= ((coll-sym-rtrim g) x) ((coll-sym-rtrim g) y)))))
  ;; NO PAD: no rtrim axiom, so key_c(x) = key_c(rtrim_sp(x)) is not entailed.
  (define np (make-coll-sym 'utf8mb4_0900_ai_ci))
  (check-false (entails? np (list x) (= ((coll-sym-key np) x) ((coll-sym-key np) ((coll-sym-rtrim np) x)))))
  ;; Instance count: |T| + |T|^2 + |T|^3 + |T|^2 + |T| (PAD) for general_ci, |T| = 3.
  (check-equal? (length (coll-ground-axioms g (list x y z))) (+ 3 9 27 9 3))
  ;; Fresh symbols per make-coll-sym: two instances do not share key_c.
  (check-false (entails? g (list x) (= (gkey x) ((coll-sym-key (make-coll-sym 'utf8mb3_general_ci)) x)))))
