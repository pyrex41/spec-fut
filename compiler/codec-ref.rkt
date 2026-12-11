#lang racket/base
;; Codec reference, part 1 (G2-30a; G2-DESIGN §1.3, §1.7, §1.8, §2.2, §3.4, §4.1;
;; G2-LANGUAGE §1.1, §2; Critic C9, C13).
;;
;; Class `checked` (checks/tcb-report.sh): not counted in TCB-K or TCB-Q. Its
;; differential is checks/check-codec.sh (the `codec` flake check):
;;   php    every serializer, request rule, PHP value rule and cursor case in
;;          checks/codec/php-corpus.tsv, byte-equal with the live PHP 8.2 run of
;;          checks/codec/php-ref.php and with the recorded checks/codec/php-fixtures.tsv;
;;   attrs  (codec-attrs) every string of checks/codec/text-corpus.tsv, attribute by
;;          attribute, against MySQL 8.0.46 under S0: CHAR_LENGTH, LENGTH, the
;;          trailing-space probe and the max-code-point probe.
;;   key    (codec-key) every pair of checks/codec/key-corpus.tsv strings per
;;          collation: text-key equality against MySQL `=` under that column collation.
;; Mutants: QM-46 (byte counted as char), QM-47 (trail_sp off by one), VT17-F2
;; (F2 emits +00:00 for Z) and QM-22 (unicode_ci `ascii` key without rtrim, applied to
;; q-coll, whose key the codec interns), each killed by check-codec.sh.
;;
;; What it computes:
;;   text attributes   char_len byte_len trail_sp max_cp (the K-IR text words other
;;                     than the key, §2.2), the text domains and len_ok (§1.3);
;;   wire serializers  the closed registry of G2-LANGUAGE §2 (VT-17 F1-F8 and the
;;                     named spellings); F7 is [OPEN] and refuses;
;;   request rules     empty_to_null, trim, floor, clamp, max_len, default (A10), and
;;                     the R-g2s entries php_empty_to_null and php_loose_eq (consumer
;;                     only, G2S-DAG G2-30a row); date_input (VT-18) is not part 1;
;;   cursor codec      VT-24 / ERR-10, transcribed from the PHP backend @a0d8fa2d
;;                     CursorPaginator.php:334-508 (decodeCursor, encodeCursor,
;;                     payloadKey), including its error messages;
;;   decode policies   refuse | quarantine | map | report over a 3VL verdict (§4.1);
;;   literals          fixture/scenario literal -> words (consumer only, G2S-DAG).
;;   collation key     text-key (G2-30b): key = intern(q-coll key_c(x)) under the column
;;                     collation. There is no second key function (Critic C8): the key
;;                     bytes are q-coll's coll-key; this module only interns them, per
;;                     request (make-key-interner), into the K-IR `key` word. Its
;;                     differential is the codec-key leg of check-codec.sh (key equality ==
;;                     MySQL `=` under the column collation, every corpus pair), mutant QM-22.
;;
;; PHP values: 'null, #t/#f, exact integers (PHP int, 64-bit), flonums (PHP float),
;; strings, and (parr pairs) for PHP arrays (ordered (key . value) pairs, keys an
;; exact integer or a string). 'absent is a request field that is not present.
(require racket/list racket/string "q-coll.rkt")
(provide (struct-out exn:codec) (struct-out parr) (struct-out tattrs) (struct-out dres)
         parr-ref parr-has-key?
         php-json-decode php-json-encode php-numeric
         text-attrs text-domain-ok? text-len-ok? make-key-interner key-interner? text-key
         days-from-civil civil-from-days date-in-range? datetime-in-range? timestamp-in-range?
         format-date format-datetime
         wire-formats serialize
         decode-rule decode-apply php-loose-eq php-empty?
         payload-key cursor-encode cursor-decode clamp-limit
         apply-decode-policy decode-literal)

;; ---- errors ---------------------------------------------------------------
;; code: a symbol naming the outcome (bad_string, invalid_cursor, not_numeric, ...).
(struct exn:codec exn:fail (code) #:transparent)
(define (codec-fail code fmt . args)
  (raise (exn:codec (apply format fmt args) (current-continuation-marks) code)))

;; ---- PHP arrays -----------------------------------------------------------
(struct parr (pairs) #:transparent)
(define (parr-has-key? a k) (and (assoc k (parr-pairs a)) #t))
(define (parr-ref a k [default 'null])
  (cond [(assoc k (parr-pairs a)) => cdr] [else default]))

;; PHP array key normalisation: a decimal-integer string in int64 becomes an int key.
(define (php-array-key s)
  (if (and (regexp-match? #px"^(0|-?[1-9][0-9]*)$" s) (not (equal? s "-0")))
      (let ([n (string->number s)])
        (if (and (>= n (- (expt 2 63))) (< n (expt 2 63))) n s))
      s))
(define (parr-set pairs k v)
  (if (assoc k pairs)
      (for/list ([p pairs]) (if (equal? (car p) k) (cons k v) p))
      (append pairs (list (cons k v)))))

;; ---- PHP json_decode($json, true) ------------------------------------------
;; Strict RFC 8259 as PHP's scanner reads it: whitespace is space/TAB/LF/CR; input
;; must be valid UTF-8; \u escapes pair surrogates and a lone surrogate is an
;; error; an int outside int64 becomes a float; "-0" is int 0; the default depth 512
;; admits 511 nested arrays/objects (measured against PHP 8.2, php-corpus.tsv).
;; Returns the value, or raises exn:codec 'bad_json.
(define json-depth 511)
(define (php-json-decode in)
  (define s (cond [(bytes? in) (or (bytes->string/utf-8* in) (codec-fail 'bad_json "invalid UTF-8"))]
                  [else in]))
  (define n (string-length s))
  (define pos 0)
  (define (bad why) (codec-fail 'bad_json "json: ~a at ~a" why pos))
  (define (peek) (if (< pos n) (string-ref s pos) #f))
  (define (ws!) (let loop () (when (memv (peek) '(#\space #\tab #\newline #\return)) (set! pos (add1 pos)) (loop))))
  (define (lit! word v)
    (if (and (<= (+ pos (string-length word)) n) (string=? (substring s pos (+ pos (string-length word))) word))
        (begin (set! pos (+ pos (string-length word))) v)
        (bad "bad literal")))
  (define (hex4!)
    (unless (<= (+ pos 4) n) (bad "short \\u"))
    (define h (substring s pos (+ pos 4)))
    (unless (regexp-match? #px"^[0-9a-fA-F]{4}$" h) (bad "bad \\u"))
    (set! pos (+ pos 4))
    (string->number h 16))
  (define (str!)
    (set! pos (add1 pos))
    (let loop ([acc '()])
      (define c (peek))
      (cond
        [(not c) (bad "unterminated string")]
        [(char=? c #\") (set! pos (add1 pos)) (list->string (reverse acc))]
        [(char<? c #\space) (bad "control character in string")]
        [(char=? c #\\)
         (set! pos (add1 pos))
         (define e (peek))
         (set! pos (add1 pos))
         (case e
           [(#\") (loop (cons #\" acc))] [(#\\) (loop (cons #\\ acc))] [(#\/) (loop (cons #\/ acc))]
           [(#\b) (loop (cons #\backspace acc))] [(#\f) (loop (cons #\page acc))]
           [(#\n) (loop (cons #\newline acc))] [(#\r) (loop (cons #\return acc))]
           [(#\t) (loop (cons #\tab acc))]
           [(#\u)
            (define u (hex4!))
            (cond
              [(<= #xD800 u #xDBFF)
               (unless (and (< (add1 pos) n) (char=? (string-ref s pos) #\\) (char=? (string-ref s (add1 pos)) #\u))
                 (bad "lone high surrogate"))
               (set! pos (+ pos 2))
               (define lo (hex4!))
               (unless (<= #xDC00 lo #xDFFF) (bad "bad low surrogate"))
               (loop (cons (integer->char (+ #x10000 (* (- u #xD800) #x400) (- lo #xDC00))) acc))]
              [(<= #xDC00 u #xDFFF) (bad "lone low surrogate")]
              [else (loop (cons (integer->char u) acc))])]
           [else (bad "bad escape")])]
        [else (set! pos (add1 pos)) (loop (cons c acc))])))
  (define (num!)
    (define m (regexp-match #px"^-?(0|[1-9][0-9]*)(\\.[0-9]+)?([eE][+-]?[0-9]+)?" s pos))
    (unless m (bad "bad number"))
    (set! pos (+ pos (string-length (car m))))
    (if (or (caddr m) (cadddr m))
        (string->number (car m) 10 'number-or-false 'decimal-as-inexact)
        (let ([k (string->number (car m))])
          (if (and (>= k (- (expt 2 63))) (< k (expt 2 63))) k (exact->inexact k)))))
  (define (value! depth)
    (ws!)
    (define c (peek))
    (cond
      [(not c) (bad "unexpected end")]
      [(char=? c #\{)
       (when (> (add1 depth) json-depth) (bad "depth"))
       (set! pos (add1 pos)) (ws!)
       (if (eqv? (peek) #\})
           (begin (set! pos (add1 pos)) (parr '()))
           (let loop ([pairs '()])
             (ws!)
             (unless (eqv? (peek) #\") (bad "object key"))
             (define k (str!))
             (ws!)
             (unless (eqv? (peek) #\:) (bad "colon"))
             (set! pos (add1 pos))
             (define v (value! (add1 depth)))
             (ws!)
             (define pairs* (parr-set pairs (php-array-key k) v))
             (case (peek)
               [(#\,) (set! pos (add1 pos)) (loop pairs*)]
               [(#\}) (set! pos (add1 pos)) (parr pairs*)]
               [else (bad "object")])))]
      [(char=? c #\[)
       (when (> (add1 depth) json-depth) (bad "depth"))
       (set! pos (add1 pos)) (ws!)
       (if (eqv? (peek) #\])
           (begin (set! pos (add1 pos)) (parr '()))
           (let loop ([acc '()] [i 0])
             (define v (value! (add1 depth)))
             (ws!)
             (define acc* (cons (cons i v) acc))
             (case (peek)
               [(#\,) (set! pos (add1 pos)) (loop acc* (add1 i))]
               [(#\]) (set! pos (add1 pos)) (parr (reverse acc*))]
               [else (bad "array")])))]
      [(char=? c #\") (str!)]
      [(char=? c #\t) (lit! "true" #t)]
      [(char=? c #\f) (lit! "false" #f)]
      [(char=? c #\n) (lit! "null" 'null)]
      [else (num!)]))
  (define v (value! 0))
  (ws!)
  (unless (= pos n) (bad "trailing content"))
  v)

(define (bytes->string/utf-8* b)
  (with-handlers ([exn:fail:contract? (lambda (_) #f)]) (bytes->string/utf-8 b)))

;; ---- PHP json_encode -------------------------------------------------------
;; flags: 'unescaped-unicode (JSON_UNESCAPED_UNICODE). U+2028/U+2029 stay escaped,
;; '/' is escaped, control characters are \b \f \n \r \t or \u00xx (lowercase hex).
;; Floats use php_gcvt with serialize_precision -1 (17 significant digits, shortest
;; round trip; exponent form when decpt > 17 or decpt < -3), with no ".0".
(define (php-json-encode v #:flags [flags '()])
  (define uu? (memq 'unescaped-unicode flags))
  (define (hex4 n) (string-append "\\u" (string-downcase (~r4 n))))
  (define (str s)
    (string-append
     "\""
     (apply string-append
            (for/list ([c (in-string s)])
              (define n (char->integer c))
              (cond
                [(char=? c #\") "\\\""] [(char=? c #\\) "\\\\"] [(char=? c #\/) "\\/"]
                [(= n 8) "\\b"] [(= n 12) "\\f"] [(= n 10) "\\n"] [(= n 13) "\\r"] [(= n 9) "\\t"]
                [(< n #x20) (hex4 n)]
                [(< n #x80) (string c)]
                [(or (= n #x2028) (= n #x2029)) (hex4 n)]
                [uu? (string c)]
                [(< n #x10000) (hex4 n)]
                [else (let ([m (- n #x10000)])
                        (string-append (hex4 (+ #xD800 (quotient m #x400))) (hex4 (+ #xDC00 (remainder m #x400)))))])))
     "\""))
  (let enc ([v v])
    (cond
      [(eq? v 'null) "null"]
      [(eq? v #t) "true"]
      [(eq? v #f) "false"]
      [(exact-integer? v) (number->string v)]
      [(flonum? v) (php-gcvt v)]
      [(string? v) (str v)]
      [(parr? v)
       (define ps (parr-pairs v))
       (if (for/and ([p ps] [i (in-naturals)]) (eqv? (car p) i))
           (string-append "[" (string-join (map (lambda (p) (enc (cdr p))) ps) ",") "]")
           (string-append "{" (string-join (for/list ([p ps])
                                              (string-append (str (let ([k (car p)]) (if (string? k) k (number->string k))))
                                                             ":" (enc (cdr p)))) ",") "}"))]
      [else (codec-fail 'unencodable "json_encode: no PHP value ~s" v)])))

(define (~r4 n)
  (define h (number->string n 16))
  (string-append (make-string (- 4 (string-length h)) #\0) h))

;; Shortest round-trip digits of a finite flonum: (values sign digits decpt), the
;; value being 0.digits * 10^decpt. Racket prints the shortest round-trip form.
(define (float-digits x)
  (define neg? (or (< x 0.0) (eqv? x -0.0)))
  (define t (number->string (abs x)))
  (define-values (mant ex)
    (let ([m (regexp-match #px"^([0-9.]+)(?:e([+-]?[0-9]+))?$" t)])
      (unless m (codec-fail 'unencodable "float ~a" t))
      (values (cadr m) (if (caddr m) (string->number (caddr m)) 0))))
  (define parts (string-split mant "." #:trim? #f))
  (define ip (car parts))
  (define fp (if (null? (cdr parts)) "" (cadr parts)))
  (define all (string-append ip fp))
  (define lead (let loop ([i 0]) (if (and (< i (string-length all)) (char=? (string-ref all i) #\0)) (loop (add1 i)) i)))
  (define d1 (substring all lead))
  (define d (string-trim d1 "0" #:left? #f #:repeat? #t))
  (if (string=? d "")
      (values neg? "0" 1)
      (values neg? d (+ (- (string-length ip) lead) ex))))

(define (php-gcvt x)
  (unless (and (not (nan? x)) (not (infinite? x))) (codec-fail 'unencodable "json_encode: inf/nan"))
  (define-values (neg? digits decpt) (float-digits x))
  (gcvt-format neg? digits decpt 17 "e"))

;; php_gcvt's three layouts for 0.digits * 10^decpt.
(define (gcvt-format neg? digits decpt ndigit echar)
  (define sign (if neg? "-" ""))
  (define nd (string-length digits))
  (cond
    [(if (< decpt 0) (< decpt -3) (> decpt ndigit))
     (define e (sub1 decpt))
     (string-append sign (substring digits 0 1) "."
                    (if (= nd 1) "0" (substring digits 1))
                    echar (if (< e 0) "-" "+") (number->string (abs e)))]
    [(< decpt 0)
     (string-append sign "0." (make-string (- decpt) #\0) digits)]
    [(= decpt 0) (string-append sign "0." digits)]
    [(>= decpt nd) (string-append sign digits (make-string (- decpt nd) #\0))]
    [else (string-append sign (substring digits 0 decpt) "." (substring digits decpt))]))

(define (nan? x) (not (= x x)))
(define (infinite? x) (and (= x x) (or (= x +inf.0) (= x -inf.0))))

;; PHP 8 numeric string: optional leading whitespace, a number, optional trailing
;; whitespace (" \t\n\r\v\f"). Returns an int (integer form within int64) or a
;; float, or #f when the string is not numeric.
(define (php-numeric s)
  (define m (regexp-match #px"^[ \t\n\r\v\f]*([+-]?)([0-9]*)(?:\\.([0-9]*))?([eE][+-]?[0-9]+)?[ \t\n\r\v\f]*$" s))
  (define dot? (regexp-match? #px"^[ \t\n\r\v\f]*[+-]?[0-9]*\\." s))
  (cond
    [(not m) #f]
    [(and (string=? (caddr m) "") (member (cadddr m) '(#f ""))) #f]
    [(and (not dot?) (not (list-ref m 4)))
     (define k (* (if (string=? (cadr m) "-") -1 1) (string->number (caddr m))))
     (if (int64? k) k (exact->inexact k))]
    [else
     (string->number (string-append (cadr m) (if (string=? (caddr m) "") "0" (caddr m)) "."
                                    (if (member (cadddr m) '(#f "")) "0" (cadddr m)) (or (list-ref m 4) ""))
                     10 'number-or-false 'decimal-as-inexact)]))

;; PHP 8 float -> string (`precision` = 14, %.14G as zend_gcvt prints it): the
;; form `==` uses when a float meets a non-numeric string.
(define (php-float->string14 x)
  (cond
    [(nan? x) "NAN"] [(= x +inf.0) "INF"] [(= x -inf.0) "-INF"]
    [(= x 0.0) (if (eqv? x -0.0) "-0" "0")]
    [else
     (define q (inexact->exact (abs x)))
     (define e (let loop ([e 0]) (cond [(>= q (expt 10 e)) (loop (add1 e))]
                                       [(< q (expt 10 (sub1 e))) (loop (sub1 e))]
                                       [else e])))
     (define r0 (round (* q (expt 10 (- 14 e)))))
     (define-values (r e*) (if (>= r0 (expt 10 14)) (values (round (/ r0 10)) (add1 e)) (values r0 e)))
     (define digits (string-trim (number->string r) "0" #:left? #f #:repeat? #t))
     (gcvt-format (< x 0) digits e* 14 "E")]))

;; ---- text attributes (§2.2, §1.3) ------------------------------------------
;; char_len: code points (MySQL CHAR_LENGTH); byte_len: UTF-8 bytes (LENGTH; utf8mb3
;; and utf8mb4 agree on the BMP); trail_sp: trailing U+0020 only; max_cp: the largest
;; code point, 0 for "". utf8mb3 forces `bmp`: a code point above U+FFFF is
;; bad_string (ERR-03) before SQL. Other charsets are not in part 1.
(struct tattrs (char-len byte-len trail-sp max-cp) #:transparent)
(define (utf8-len c)
  (define n (char->integer c))
  (cond [(< n #x80) 1] [(< n #x800) 2] [(< n #x10000) 3] [else 4]))
(define (count-trailing-spaces s)
  (let loop ([i (string-length s)] [k 0])
    (if (and (> i 0) (char=? (string-ref s (sub1 i)) #\space)) (loop (sub1 i) (add1 k)) k)))
(define (text-attrs s [charset 'utf8mb4])
  (unless (memq charset '(utf8mb3 utf8mb4))
    (codec-fail 'unsupported_charset "text-attrs: charset ~a is not in codec part 1" charset))
  (define byte-len (for/sum ([c (in-string s)]) (utf8-len c)))
  (define char-len (string-length s))
  (define trail-sp (count-trailing-spaces s))
  (define max-cp (for/fold ([m 0]) ([c (in-string s)]) (max m (char->integer c))))
  (when (and (eq? charset 'utf8mb3) (> max-cp #xFFFF))
    (codec-fail 'bad_string "utf8mb3 text with code point U+~a above U+FFFF" (number->string max-cp 16)))
  (tattrs char-len byte-len trail-sp max-cp))

;; The domains of G2-LANGUAGE §1.1 (regex:<pattern> is not part 1).
(define (text-domain-ok? s dom)
  (case dom
    [(bmp) (for/and ([c (in-string s)]) (<= (char->integer c) #xFFFF))]
    [(ascii) (for/and ([c (in-string s)]) (<= #x20 (char->integer c) #x7E))]
    [(ascii_alnum) (regexp-match? #px"^[0-9A-Za-z]*$" s)]
    [(no_ctl) (for/and ([c (in-string s)]) (>= (char->integer c) #x20))]
    [(opaque_store) #t]
    ;; Laravel Str::isUuid / Str::isUlid [I].
    [(format:uuid) (regexp-match? #px"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$" s)]
    [(format:ulid) (and (regexp-match? #px"^[0-9A-HJKMNP-TV-Za-hjkmnp-tv-z]{26}$" s)
                        (char<=? (string-ref s 0) #\7))]
    [else (codec-fail 'unknown_domain "text domain ~a is not in codec part 1" dom)]))

;; MySQL strict 1406 (DIALECT §4): rejected iff len_unit - trail_sp > n.
(define (text-len-ok? a n [unit 'char])
  (<= (- (if (eq? unit 'byte) (tattrs-byte-len a) (tattrs-char-len a)) (tattrs-trail-sp a)) n))

;; ---- collation key (G2-30b; §2.2, §2.7; Critic C8, C22) ---------------------
;; key = intern(key_c(x)): key_c is q-coll's coll-key (the one key function); interning
;; maps each distinct (collation, key bytes) of one request to a fresh natural number, so
;; equal ids <=> equal keys under the same collation, and ids of different collations
;; never coincide. A new interner per request (spec literals are interned through the
;; same interner as declared input words, A5).
(struct key-interner (table [next #:mutable]))
(define (make-key-interner) (key-interner (make-hash) 0))
;; utf8mb3 collations take `bmp` text only (bad_string before SQL, as text-attrs); a
;; character outside q-coll's domain for the collation (table or `ascii`) fails closed
;; with key_domain, never a guessed key.
(define (text-key s collation ki)
  (define c (with-handlers ([exn:fail? (lambda (e) (codec-fail 'unknown_collation "~a" (exn-message e)))])
              (coll-named collation)))
  (when (eq? (coll-charset c) 'utf8mb3) (text-attrs s 'utf8mb3))
  (define k (with-handlers ([(lambda (e) (and (exn:fail? e) (not (exn:codec? e))))
                             (lambda (e) (codec-fail 'key_domain "~a" (exn-message e)))])
              (coll-key (coll-name c) s)))
  (define t (key-interner-table ki))
  (define ck (cons (coll-name c) k))
  (or (hash-ref t ck #f)
      (let ([id (key-interner-next ki)])
        (hash-set! t ck id)
        (set-key-interner-next! ki (add1 id))
        id)))

;; ---- dates (§1.7) ----------------------------------------------------------
;; date: days since 1970-01-01 in 1000-01-01..9999-12-31; datetime: naive µs;
;; timestamp: UTC µs in [1970-01-01 00:00:01, 2038-01-19 03:14:07.999999].
(define (days-from-civil y m d)
  (define y* (if (<= m 2) (sub1 y) y))
  (define era (floor (/ y* 400)))
  (define yoe (- y* (* era 400)))
  (define doy (+ (quotient (+ (* 153 (+ m (if (> m 2) -3 9))) 2) 5) (sub1 d)))
  (define doe (+ (* yoe 365) (quotient yoe 4) (- (quotient yoe 100)) doy))
  (+ (* era 146097) doe -719468))
(define (civil-from-days z)
  (define z* (+ z 719468))
  (define era (floor (/ z* 146097)))
  (define doe (- z* (* era 146097)))
  (define yoe (quotient (- doe (quotient doe 1460) (- (quotient doe 36524)) (quotient doe 146096)) 365))
  (define doy (- doe (- (+ (* 365 yoe) (quotient yoe 4)) (quotient yoe 100))))
  (define mp (quotient (+ (* 5 doy) 2) 153))
  (define d (add1 (- doy (quotient (+ (* 153 mp) 2) 5))))
  (define m (if (< mp 10) (+ mp 3) (- mp 9)))
  (values (+ yoe (* era 400) (if (<= m 2) 1 0)) m d))
(define us/day 86400000000)
(define date-lo (days-from-civil 1000 1 1))
(define date-hi (days-from-civil 9999 12 31))
(define (date-in-range? d) (and (exact-integer? d) (<= date-lo d date-hi)))
(define (datetime-in-range? u) (and (exact-integer? u) (<= (* date-lo us/day) u (sub1 (* (add1 date-hi) us/day)))))
(define ts-lo 1000000)
(define ts-hi (+ (* 2147483647 1000000) 999999))
(define (timestamp-in-range? u) (and (exact-integer? u) (<= ts-lo u ts-hi)))

(define (pad n w) (let ([s (number->string n)]) (string-append (make-string (max 0 (- w (string-length s))) #\0) s)))
(define (format-date days)
  (define-values (y m d) (civil-from-days days))
  (string-append (pad y 4) "-" (pad m 2) "-" (pad d 2)))
;; (values "Y-m-d" "H:i:s" "u") of a µs instant (floor division: pre-1970 is correct).
(define (dt-parts u)
  (define days (floor (/ u us/day)))
  (define r (- u (* days us/day)))
  (define secs (quotient r 1000000))
  (values (format-date days)
          (string-append (pad (quotient secs 3600) 2) ":" (pad (remainder (quotient secs 60) 60) 2) ":" (pad (remainder secs 60) 2))
          (pad (remainder r 1000000) 6)))
(define (format-datetime u fmt)
  (define-values (ymd hms us) (dt-parts u))
  (case fmt
    [(F2) (string-append ymd "T" hms "Z")]
    [(F4) (string-append ymd "T" hms "+00:00")]
    [(F5) (string-append ymd " " hms)]
    [(F6) (string-append ymd "T" hms "." us "Z")]
    [(F8) (string-append ymd " " hms "." us)]
    [else (codec-fail 'unknown_wire_format "format-datetime ~a" fmt)]))

;; ---- wire serializers (VT-17; G2-LANGUAGE §2) ------------------------------
;; (serialize name kind v [arg]) -> the field's JSON text (PHP json_encode, flags 0).
;; kind: date (days) | datetime | timestamp (µs) | bool (0/1) | decimal (scaled int,
;; arg = scale) | enum (the wire spelling string) | text (string).
;; Carbon: toIso8601ZuluString = 'Y-m-d\TH:i:s\Z' (UTC), toIso8601String = DATE_ATOM,
;; toISOString = 'Y-m-d\TH:i:s.u\Z' (UTC) [I]; the app zone is UTC (S0 pin).
(define wire-formats
  '(F1_ymd F2_iso_zulu F3_date_as_zulu_midnight F4_iso_offset F5_ymd_hms F6_iso_micro_zulu
    F7_project_tz F8_cursor json_bool yes_no zero_one decimal_number decimal_string enum_spelling))
(define (wire-name name)
  (define s (string-replace (if (symbol? name) (symbol->string name) name) "-" "_"))
  (or (for/first ([f wire-formats] #:when (string-ci=? (symbol->string f) s)) f)
      (codec-fail 'unknown_wire_format "wire format ~a is not in the closed registry (VT-17)" name)))
(define (need kind want name)
  (unless (memq kind want) (codec-fail 'wire_type "wire format ~a does not take a ~a value" name kind)))
(define (instant kind v)
  (unless (case kind [(timestamp) (timestamp-in-range? v)] [else (datetime-in-range? v)])
    (codec-fail 'out_of_range "~a value ~a out of range" kind v))
  v)
(define (serialize name kind v [arg #f])
  (define f (wire-name name))
  (define js (lambda (s) (php-json-encode s)))
  (case f
    [(F1_ymd) (need kind '(date) f)
              (unless (date-in-range? v) (codec-fail 'out_of_range "date ~a" v))
              (js (format-date v))]
    [(F3_date_as_zulu_midnight) (need kind '(date) f)
              (unless (date-in-range? v) (codec-fail 'out_of_range "date ~a" v))
              (js (string-append (format-date v) "T00:00:00Z"))]
    [(F2_iso_zulu) (need kind '(datetime timestamp) f) (js (format-datetime (instant kind v) 'F2))]
    [(F4_iso_offset) (need kind '(datetime timestamp) f) (js (format-datetime (instant kind v) 'F4))]
    [(F5_ymd_hms) (need kind '(datetime timestamp) f) (js (format-datetime (instant kind v) 'F5))]
    [(F6_iso_micro_zulu) (need kind '(datetime timestamp) f) (js (format-datetime (instant kind v) 'F6))]
    [(F8_cursor) (need kind '(datetime timestamp) f) (js (format-datetime (instant kind v) 'F8))]
    [(F7_project_tz)
     (codec-fail 'open "F7_project_tz is [OPEN] (VT-17: whether the shift survives serialization; pinned tzdata)")]
    [(json_bool) (need kind '(bool) f) (if (eqv? v 1) "true" "false")]
    [(yes_no) (need kind '(bool) f) (js (if (eqv? v 1) "Yes" "No"))]
    [(zero_one) (need kind '(bool) f) (if (eqv? v 1) "1" "0")]
    [(decimal_string) (need kind '(decimal) f) (js (decimal->string v arg))]
    ;; RATIFY addendum 2026-12-07 [V-peer]: decimals are float JSON numbers (12.0 -> 12).
    [(decimal_number) (need kind '(decimal) f) (php-json-encode (exact->inexact (/ v (expt 10 arg))))]
    [(enum_spelling) (need kind '(enum) f) (js v)]
    [else (codec-fail 'unknown_wire_format "~a" f)]))

;; MySQL's rendering of DECIMAL(p,s): exactly s fraction digits, "0" before the point.
(define (decimal->string v s)
  (define a (abs v))
  (define ip (quotient a (expt 10 s)))
  (define fp (remainder a (expt 10 s)))
  (string-append (if (< v 0) "-" "") (number->string ip)
                 (if (> s 0) (string-append "." (pad fp s)) "")))

;; ---- request rules (VT-22/23; G2-LANGUAGE §2; A10; R-g2s) ------------------
;; A rule is a symbol or a list: empty_to_null trim floor (clamp lo hi) (max_len n)
;; (default v) php_empty_to_null (php_loose_eq v). Shen spellings with '-' are
;; accepted. A failing rule raises exn:codec with the rule's error class.
(define (rule-name r) (string->symbol (string-replace (symbol->string (if (pair? r) (car r) r)) "-" "_")))
(define (php-empty? v)
  (or (eq? v 'null) (eq? v #f) (eqv? v 0) (and (flonum? v) (= v 0.0))
      (equal? v "") (equal? v "0") (and (parr? v) (null? (parr-pairs v)))))
(define php-ws (list #\space #\tab #\newline #\return #\nul (integer->char 11)))
(define (php-trim s)
  (define n (string-length s))
  (define a (let loop ([i 0]) (if (and (< i n) (memv (string-ref s i) php-ws)) (loop (add1 i)) i)))
  (define b (let loop ([j n]) (if (and (> j a) (memv (string-ref s (sub1 j)) php-ws)) (loop (sub1 j)) j)))
  (substring s a b))
(define (int64? k) (and (exact-integer? k) (>= k (- (expt 2 63))) (< k (expt 2 63))))
(define (decode-rule r v)
  (case (rule-name r)
    ;; Laravel ConvertEmptyStringsToNull: '' -> null, recursively in arrays.
    [(empty_to_null)
     (let e ([v v]) (cond [(equal? v "") 'null]
                          [(parr? v) (parr (for/list ([p (parr-pairs v)]) (cons (car p) (e (cdr p)))))]
                          [else v]))]
    [(trim) (cond [(string? v) (php-trim v)]
                  [(memq v '(null absent)) v]
                  [else (codec-fail 'bad_input "trim: not a string")])]
    ;; value_impact: (int) floor(v) over a number or a PHP numeric string [I].
    [(floor) (cond [(memq v '(null absent)) v]
                   [else
                    (define x (cond [(exact-integer? v) v] [(flonum? v) v]
                                    [(string? v) (or (php-numeric v) (codec-fail 'not_numeric "floor: not numeric"))]
                                    [else (codec-fail 'not_numeric "floor: not numeric")]))
                    ;; PHP floor() returns a float even for an int argument, so an int
                    ;; near 2^63 rounds to 2^63 and is out of range (php-corpus.tsv).
                    (define f (floor (exact->inexact x)))
                    (when (or (nan? f) (infinite? f)) (codec-fail 'out_of_range "floor: not finite"))
                    (define k (inexact->exact f))
                    (unless (int64? k) (codec-fail 'out_of_range "floor: ~a outside int64" k))
                    k])]
    ;; limit (ERR-10): clamped, never rejected; an int or an integer string [I].
    [(clamp) (cond [(memq v '(null absent)) v]
                   [else
                    (define k (cond [(int64? v) v]
                                    [(and (string? v) (regexp-match? #px"^-?[0-9]+$" v)) (string->number v)]
                                    [else (codec-fail 'not_int "clamp: not an integer")]))
                    (max (cadr r) (min (caddr r) k))])]
    ;; Laravel max:n on a string counts characters (mb_strlen).
    [(max_len) (if (and (string? v) (> (string-length v) (cadr r)))
                   (codec-fail 'too_long "max_len ~a" (cadr r))
                   v)]
    [(default) (if (memq v '(null absent)) (cadr r) v)]
    [(php_empty_to_null) (if (and (not (eq? v 'absent)) (php-empty? v)) 'null v)]
    [(php_loose_eq) (if (eq? v 'absent) #f (php-loose-eq v (cadr r)))]
    [(date_input) (codec-fail 'not_implemented "date_input (VT-18) is not in codec part 1 (G2-30a)")]
    [else (codec-fail 'unknown_rule "decode rule ~a is not in the closed registry" r)]))
(define (decode-apply rules v)
  (for/fold ([v v]) ([r rules]) (decode-rule r v)))

;; PHP 8 `==` over JSON-decoded scalars and arrays.
(define (php-loose-eq a b)
  (define (num? x) (or (exact-integer? x) (flonum? x)))
  (define (to-bool x) (not (php-empty? x)))
  (define (num-str x) (and (string? x) (php-numeric x)))
  (define (num= x y) (= x y))
  (cond
    [(and (eq? a 'null) (eq? b 'null)) #t]
    [(or (boolean? a) (boolean? b)) (eq? (to-bool a) (to-bool b))]
    [(eq? a 'null) (php-loose-eq-null b)]
    [(eq? b 'null) (php-loose-eq-null a)]
    [(and (num? a) (num? b)) (num= a b)]
    [(and (num? a) (string? b)) (let ([n (num-str b)]) (if n (num= a n) (string=? (php-num->string a) b)))]
    [(and (string? a) (num? b)) (php-loose-eq b a)]
    [(and (string? a) (string? b))
     (let ([x (num-str a)] [y (num-str b)]) (if (and x y) (num= x y) (string=? a b)))]
    [(and (parr? a) (parr? b))
     (and (= (length (parr-pairs a)) (length (parr-pairs b)))
          (for/and ([p (parr-pairs a)])
            (and (parr-has-key? b (car p)) (php-loose-eq (cdr p) (parr-ref b (car p))))))]
    [else #f]))
(define (php-loose-eq-null x)
  (cond [(string? x) (string=? x "")] [(parr? x) (null? (parr-pairs x))] [else (php-empty? x)]))
;; PHP 8 int/float -> string as `==` uses it.
(define (php-num->string x)
  (if (exact-integer? x) (number->string x) (php-float->string14 x)))

;; ---- cursor codec (VT-24, ERR-10) ------------------------------------------
;; Transcribed from the PHP backend @a0d8fa2d app/Rest/V3/Classes/Pagination/CursorPaginator.php.
(define (row-attribute col)
  (define m (regexp-match #px"^.*\\.([^.]*)$" col))
  (if m (cadr m) col))
;; payloadKey (:488-493): bare name, 'created' published as 'created_at'.
(define (payload-key col)
  (define a (row-attribute col))
  (if (string=? a "created") "created_at" a))
;; :140 limit clamp.
(define (clamp-limit k) (max 1 (min 5000 k)))

;; encodeCursor (:440-478). values: (col . v) in cursor-column order, v a PHP value
;; or (list 'datetime µs), formatted 'Y-m-d H:i:s.u'. direction "n" | "p".
(define (cursor-encode resource direction scope values)
  (define payload
    (append (list (cons "r" resource) (cons "d" direction))
            (if scope (list (cons "s" scope)) '())
            (for/list ([kv values])
              (define v (cdr kv))
              (cons (payload-key (car kv))
                    (if (and (pair? v) (eq? (car v) 'datetime)) (format-datetime (cadr v) 'F8) v)))))
  (define json (php-json-encode (parr (for/fold ([ps '()]) ([p payload]) (parr-set ps (car p) (cdr p))))
                                #:flags '(unescaped-unicode)))
  (define b64 (base64-encode-bytes (string->bytes/utf-8 json)))
  (string-trim (list->string (for/list ([c (in-string b64)]) (case c [(#\+) #\-] [(#\/) #\_] [else c])))
               "=" #:left? #f #:repeat? #t))

;; decodeCursor (:334-431). Returns the payload array with "d" set, or raises
;; exn:codec 'invalid_cursor whose message is PHP's InvalidCursorException message.
(define (invalid msg) (codec-fail 'invalid_cursor "~a" msg))
(define (cursor-decode token columns resource [scope #f])
  (define b64 (list->string (for/list ([c (in-string token)]) (case c [(#\-) #\+] [(#\_) #\/] [else c]))))
  (define padn (remainder (bytes-length (string->bytes/utf-8 b64)) 4))
  (define b64p (if (zero? padn) b64 (string-append b64 (make-string (- 4 padn) #\=))))
  (define raw (php-base64-decode-strict (string->bytes/utf-8 b64p)))
  (unless raw (invalid "Cursor is not valid base64url."))
  (define data (with-handlers ([exn:codec? (lambda (_) #f)]) (php-json-decode raw)))
  (unless (parr? data) (invalid "Cursor payload is not a valid JSON object."))
  (define r (parr-ref data "r"))
  (unless (and (string? r) (not (string=? r "")))
    (invalid "Cursor does not identify the resource it was issued for."))
  (unless (string=? r resource)
    (invalid (format "Cursor was issued for \"~a\" and cannot be used to page \"~a\"." r resource)))
  (when scope
    (define s (parr-ref data "s"))
    (unless (and (string? s) (not (string=? s "")))
      (invalid (format "Cursor does not identify the listing it was issued by, so it cannot be used to page \"~a\"." scope)))
    (unless (string=? s scope)
      (invalid (format "Cursor was issued by \"~a\" and cannot be used to page \"~a\"." s scope))))
  (for ([c columns])
    (define k (payload-key c))
    (unless (parr-has-key? data (php-array-key k))
      (invalid (format "Cursor is missing required field \"~a\"." k))))
  (define last-key (payload-key (last columns)))
  (when (eq? (parr-ref data (php-array-key last-key)) 'null)
    (invalid (format "Cursor field \"~a\" must not be null." last-key)))
  (define d (let ([d (parr-ref data "d")]) (if (eq? d 'null) "n" d)))
  (unless (member d '("n" "p")) (invalid "Cursor carries an unknown direction."))
  (parr (parr-set (parr-pairs data) "d" d)))

;; base64_decode($s, true) (ext/standard/base64.c): whitespace (TAB LF CR space) is
;; skipped; '=' counts padding and data after it fails; a 1-char last group fails;
;; padding must be 1 or 2 and complete the group; leftover bits are dropped.
(define b64-alphabet "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")
(define (b64-val b)
  (cond [(and (>= b 65) (<= b 90)) (- b 65)] [(and (>= b 97) (<= b 122)) (+ 26 (- b 97))]
        [(and (>= b 48) (<= b 57)) (+ 52 (- b 48))] [(= b 43) 62] [(= b 47) 63]
        [(memv b '(9 10 13 32)) -1] [else -2]))
(define (php-base64-decode-strict bs)
  (let loop ([i 0] [k 0] [padding 0] [acc '()] [cur 0])
    (cond
      [(< i (bytes-length bs))
       (define b (bytes-ref bs i))
       (cond
         [(= b 61) (loop (add1 i) k (add1 padding) acc cur)]
         [else
          (define ch (b64-val b))
          (cond
            [(= ch -1) (loop (add1 i) k padding acc cur)]
            [(or (= ch -2) (> padding 0)) #f]
            [else
             (case (remainder k 4)
               [(0) (loop (add1 i) (add1 k) padding acc (arithmetic-shift ch 2))]
               [(1) (loop (add1 i) (add1 k) padding (cons (bitwise-ior cur (arithmetic-shift ch -4)) acc)
                          (arithmetic-shift (bitwise-and ch 15) 4))]
               [(2) (loop (add1 i) (add1 k) padding (cons (bitwise-ior cur (arithmetic-shift ch -2)) acc)
                          (arithmetic-shift (bitwise-and ch 3) 6))]
               [else (loop (add1 i) (add1 k) padding (cons (bitwise-ior cur ch) acc) 0)])])])]
      [(= (remainder k 4) 1) #f]
      [(and (> padding 0) (or (> padding 2) (not (zero? (remainder (+ k padding) 4))))) #f]
      [else (apply bytes (reverse acc))])))
(define (base64-encode-bytes bs)
  (define n (bytes-length bs))
  (define out
    (for/list ([i (in-range 0 n 3)])
      (define b0 (bytes-ref bs i))
      (define b1 (if (< (+ i 1) n) (bytes-ref bs (+ i 1)) 0))
      (define b2 (if (< (+ i 2) n) (bytes-ref bs (+ i 2)) 0))
      (define w (+ (arithmetic-shift b0 16) (arithmetic-shift b1 8) b2))
      (define cs (for/list ([sh '(18 12 6 0)]) (string-ref b64-alphabet (bitwise-and (arithmetic-shift w (- sh)) 63))))
      (list->string
       (cond [(< (+ i 1) n) (if (< (+ i 2) n) cs (append (take cs 3) (list #\=)))]
             [else (append (take cs 2) (list #\= #\=))]))))
  (apply string-append out))

;; ---- decode policies (§4.1) -------------------------------------------------
;; verdict: 'T | 'F | 'U from the legacy predicate under 3VL; U is a violation
;; (fail closed). policy: refuse | quarantine | map | report. Result kinds:
;; keep (row unchanged), drop (quarantined, reported), refuse (the op fails with
;; the declared error), mapped (map-fn applied), report (kept, reported).
(struct dres (kind row reported?) #:transparent)
(define (apply-decode-policy policy verdict row #:map [map-fn #f])
  (unless (memq verdict '(T F U)) (codec-fail 'bad_verdict "verdict ~a" verdict))
  (if (eq? verdict 'T)
      (dres 'keep row #f)
      (case policy
        [(refuse) (dres 'refuse row #t)]
        [(quarantine) (dres 'drop #f #t)]
        [(map) (unless (procedure? map-fn) (codec-fail 'bad_policy "map policy without a map function"))
               (dres 'mapped (map-fn row) #t)]
        [(report) (dres 'report row #t)]
        [else (codec-fail 'bad_policy "decode policy ~a" policy)])))

;; ---- fixture / scenario literals (consumer only; G2S-DAG G2-30a row) -------
;; type: (int lo hi) | bool | date | (datetime fsp) | (timestamp fsp) | (decimal p s)
;;       | (text charset) | (enum spelling ...). Literal: an exact integer, #t/#f or a
;; string. Returns the K-IR words value (text: (cons string tattrs)).
(define (decode-literal type lit)
  (define t (if (pair? type) (car type) type))
  (define (bad) (codec-fail 'bad_literal "literal ~s is not a ~s" lit type))
  (case t
    [(int) (if (and (exact-integer? lit) (<= (cadr type) lit (caddr type))) lit (bad))]
    [(bool) (cond [(eq? lit #t) 1] [(eq? lit #f) 0] [else (bad)])]
    [(date)
     (define m (and (string? lit) (regexp-match #px"^([0-9]{4})-([0-9]{2})-([0-9]{2})$" lit)))
     (unless m (bad))
     (define-values (y mo d) (apply values (map string->number (cdr m))))
     (define days (days-from-civil y mo d))
     (define-values (y2 mo2 d2) (civil-from-days days))
     (unless (and (= y y2) (= mo mo2) (= d d2) (date-in-range? days)) (bad))
     days]
    [(datetime timestamp)
     (define fsp (cadr type))
     (define m (and (string? lit)
                    (regexp-match #px"^([0-9]{4}-[0-9]{2}-[0-9]{2}) ([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\\.([0-9]{1,6}))?$" lit)))
     (unless m (bad))
     (define frac (or (list-ref m 5) ""))
     (unless (<= (string-length frac) fsp) (bad))
     (define days (decode-literal 'date (list-ref m 1)))
     (define-values (h mi s) (apply values (map string->number (list (list-ref m 2) (list-ref m 3) (list-ref m 4)))))
     (unless (and (< h 24) (< mi 60) (< s 60)) (bad))
     (define u (+ (* days us/day) (* (+ (* h 3600) (* mi 60) s) 1000000)
                  (if (string=? frac "") 0 (* (string->number frac) (expt 10 (- 6 (string-length frac)))))))
     (unless (if (eq? t 'timestamp) (timestamp-in-range? u) (datetime-in-range? u)) (bad))
     u]
    [(decimal)
     (define p (cadr type)) (define s (caddr type))
     (define m (and (string? lit) (regexp-match #px"^(-?)([0-9]+)(?:\\.([0-9]+))?$" lit)))
     (unless m (bad))
     (define fr (or (list-ref m 3) ""))
     (unless (<= (string-length fr) s) (bad))
     (define mag (+ (* (string->number (list-ref m 2)) (expt 10 s))
                    (if (string=? fr "") 0 (* (string->number fr) (expt 10 (- s (string-length fr)))))))
     (unless (< mag (expt 10 p)) (bad))
     (if (string=? (list-ref m 1) "-") (- mag) mag)]
    [(text) (unless (string? lit) (bad)) (cons lit (text-attrs lit (cadr type)))]
    [(enum) (or (for/first ([sp (cdr type)] [i (in-naturals)] #:when (equal? sp lit)) i) (bad))]
    [else (codec-fail 'bad_literal "literal type ~s is not in codec part 1" type)]))

(module+ test
  (require rackunit racket/file racket/runtime-path)
  (define-syntax-rule (fails code e) (check-exn (lambda (x) (and (exn:codec? x) (eq? (exn:codec-code x) code))) (lambda () e)))
  ;; text attributes
  (check-equal? (text-attrs "") (tattrs 0 0 0 0))
  (check-equal? (text-attrs "abcde   ") (tattrs 8 8 3 (char->integer #\e)))
  (check-equal? (text-attrs "é€😀 ") (tattrs 4 10 1 #x1F600))
  (check-equal? (text-attrs "a\t") (tattrs 2 2 0 97))
  (check-equal? (text-attrs (string #\a (integer->char #xA0))) (tattrs 2 3 0 #xA0))
  (fails 'bad_string (text-attrs "😀" 'utf8mb3))
  (check-equal? (text-attrs "\uFFFF" 'utf8mb3) (tattrs 1 3 0 #xFFFF))
  (fails 'unsupported_charset (text-attrs "a" 'latin1))
  ;; VT-06: a 128-char 2-byte value fits varchar(128) by characters, not bytes.
  (check-true (text-len-ok? (text-attrs (make-string 128 #\é)) 128))
  (check-false (text-len-ok? (text-attrs (make-string 129 #\é)) 128))
  (check-true (text-len-ok? (text-attrs "abcde   ") 5))
  ;; VT-09: bytes for unit byte.
  (check-false (text-len-ok? (text-attrs (make-string 32768 #\é)) 65535 'byte))
  (check-true (text-domain-ok? "Ab9" 'ascii_alnum))
  (check-false (text-domain-ok? "a b" 'ascii_alnum))
  (check-false (text-domain-ok? "a\tb" 'no_ctl))
  (check-true (text-domain-ok? "0123ABCD-0123-abcd-0123-0123456789ab" 'format:uuid))
  (check-true (text-domain-ok? "01ARZ3NDEKTSV4RRFFQ69G5FAV" 'format:ulid))
  (check-false (text-domain-ok? "81ARZ3NDEKTSV4RRFFQ69G5FAV" 'format:ulid))
;; collation key: q-coll's key, interned per request.
  (let ([ki (make-key-interner)])
    (define (k s c) (text-key s c ki))
    (check-equal? (k "a" 'utf8mb3_general_ci) (k "A  " 'utf8mb3_general_ci))
    (check-not-equal? (k "a\t" 'utf8mb3_general_ci) (k "a" 'utf8mb3_general_ci))
    (check-equal? (k "a\t " 'utf8mb3_general_ci) (k "a\t" 'utf8mb3_general_ci))
    (check-equal? (k "ß" 'utf8mb3_general_ci) (k "s" 'utf8mb3_general_ci))
    (check-not-equal? (k "ß" 'utf8mb3_general_ci) (k "ss" 'utf8mb3_general_ci))
    (check-not-equal? (k "a" 'utf8mb3_bin) (k "A" 'utf8mb3_bin))
    (check-equal? (k "a " 'utf8mb4_bin) (k "a" 'utf8mb4_bin))
    (check-equal? (k "x" 'utf8mb4_unicode_ci) (k "X " 'utf8mb4_unicode_ci))
    (check-not-equal? (k "x" 'utf8mb4_0900_ai_ci) (k "x " 'utf8mb4_0900_ai_ci))
    (check-equal? (k "x" 'utf8mb4_0900_ai_ci) (k "X" 'utf8mb4_0900_ai_ci))
    (check-equal? (k "ü" 'latin1_swedish_ci) (k "Y" 'latin1_swedish_ci))
    ;; same key, different collations: different ids (no cross-collation equality)
    (check-not-equal? (k "a" 'utf8mb3_bin) (k "a" 'utf8mb4_bin))
    ;; ids are dense from 0 in a fresh interner (request scope)
    (check-equal? (text-key "z" 'utf8mb3_general_ci (make-key-interner)) 0)
    (fails 'bad_string (k "😀" 'utf8mb3_general_ci))
    (fails 'key_domain (k "😀" 'utf8mb4_bin))
    (fails 'key_domain (k "é" 'utf8mb4_unicode_ci))
    (fails 'key_domain (k "a\tb" 'utf8mb4_0900_ai_ci))
    (fails 'key_domain (k "ā" 'latin1_swedish_ci))
    (check-equal? (k "€" 'latin1_swedish_ci) (k "€ " 'latin1_swedish_ci))
    (fails 'unknown_collation (k "a" 'utf8mb4_0900_bin))
    (fails 'unknown_collation (k "a" 'utf8mb4_general_ci)))
  ;; dates
  (check-equal? (days-from-civil 1970 1 1) 0)
  (check-equal? (format-date (days-from-civil 2000 2 29)) "2000-02-29")
  (for ([d (in-range (- date-lo 3) (+ date-lo 800))])
    (define-values (y m dd) (civil-from-days d))
    (check-equal? (days-from-civil y m dd) d))
  (check-equal? (format-datetime -1 'F8) "1969-12-31 23:59:59.999999")
  (check-equal? (serialize "F2_iso_zulu" 'datetime (decode-literal '(datetime 0) "2026-12-07 10:00:00")) "\"2026-12-07T10:00:00Z\"")
  (check-equal? (serialize 'f3-date-as-zulu-midnight 'date (decode-literal 'date "2026-12-07")) "\"2026-12-07T00:00:00Z\"")
  (check-equal? (serialize 'F8_cursor 'datetime 0) "\"1970-01-01 00:00:00.000000\"")
  (fails 'open (serialize 'F7_project_tz 'datetime 0))
  (fails 'unknown_wire_format (serialize 'F9 'datetime 0))
  (fails 'wire_type (serialize 'F1_ymd 'datetime 0))
  (fails 'out_of_range (serialize 'F2_iso_zulu 'timestamp 0))
  (check-equal? (serialize 'decimal_number 'decimal 120 1) "12")
  (check-equal? (serialize 'decimal_string 'decimal -5 1) "\"-0.5\"")
  (check-equal? (serialize 'yes_no 'bool 1) "\"Yes\"")
  ;; literals
  (fails 'bad_literal (decode-literal 'date "2026-02-30"))
  (fails 'bad_literal (decode-literal 'date "0999-12-31"))
  (fails 'bad_literal (decode-literal '(datetime 0) "2026-12-07 10:00:00.5"))
  (check-equal? (decode-literal '(decimal 5 1) "9999.9") 99999)
  (fails 'bad_literal (decode-literal '(decimal 5 1) "10000.0"))
  (fails 'bad_literal (decode-literal '(timestamp 0) "1970-01-01 00:00:00"))
  (check-equal? (decode-literal '(enum "Yes" "No") "No") 1)
  ;; request rules
  (check-equal? (decode-apply '(empty_to_null) "") 'null)
  (check-equal? (decode-apply '(trim empty-to-null) "  ") 'null)
  (check-equal? (decode-apply '(floor) 2.7) 2)
  (check-equal? (decode-apply '(floor) -2.5) -3)
  (check-equal? (decode-apply '((clamp 1 5000)) 0) 1)
  (check-equal? (decode-apply '((clamp 1 5000)) "9999") 5000)
  (check-equal? (decode-apply '(empty_to_null (default 50) (clamp 1 5000)) "") 50)
  (fails 'too_long (decode-apply '((max_len 3)) "abcd"))
  (fails 'not_implemented (decode-apply '(date_input) "2026-12-07"))
  (fails 'unknown_rule (decode-apply '(laravel_rule) "x"))
  (check-equal? (decode-apply '(php_empty_to_null) "0") 'null)
  (check-equal? (decode-apply '(php_empty_to_null) 'absent) 'absent)
  (check-true (php-loose-eq "1 " 1))
  (check-false (php-loose-eq "abc" 0))
  (check-false (php-loose-eq 'null "0"))
  ;; json
  (check-equal? (php-json-encode 1e15) "1000000000000000")
  (check-equal? (php-json-encode 1e17) "1.0e+17")
  (check-equal? (php-json-encode 0.00001) "1.0e-5")
  (check-equal? (php-json-encode -0.0) "-0")
  (check-equal? (php-json-encode "a/é\u2028") "\"a\\/\\u00e9\\u2028\"")
  (fails 'bad_json (php-json-decode "[1,]"))
  (fails 'bad_json (php-json-decode "\"\\ud800\""))
  (check-equal? (php-json-decode "{\"1\":2}") (parr '((1 . 2))))
  (check-equal? (php-json-decode "9223372036854775808") 9223372036854775808.0)
  ;; cursor round trip and ERR-10
  (define tok (cursor-encode "issues" "n" #f (list (cons "i.created" (list 'datetime 0)) (cons "i.id" 7))))
  (define back (cursor-decode tok '("i.created" "i.id") "issues"))
  (check-equal? (parr-ref back "created_at") "1970-01-01 00:00:00.000000")
  (check-equal? (parr-ref back "id") 7)
  (check-exn #rx"issued for \"issues\" and cannot be used to page \"projects\""
             (lambda () (cursor-decode tok '("created" "id") "projects")))
  (check-exn #rx"must not be null"
             (lambda () (cursor-decode (cursor-encode "issues" "n" #f '(("created" . null) ("id" . null))) '("created" "id") "issues")))
  (check-exn #rx"does not identify the listing"
             (lambda () (cursor-decode tok '("created" "id") "issues" "p1")))
  ;; decode policies: U is a violation.
  (check-equal? (apply-decode-policy 'quarantine 'U 'row) (dres 'drop #f #t))
  (check-equal? (apply-decode-policy 'refuse 'T 'row) (dres 'keep 'row #f))
  (check-equal? (apply-decode-policy 'map 'F 1 #:map add1) (dres 'mapped 2 #t)))
