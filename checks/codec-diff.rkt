#lang racket/base
;; Codec differential harness (G2-30a). Untrusted: it runs compiler/codec-ref.rkt on
;; the corpora and compares with PHP's and MySQL's outputs. Driven by
;; checks/check-codec.sh (the `codec` flake check).
;;
;;   racket checks/codec-diff.rkt php FIXTURES [CORPUS]
;;       every FIXTURES line (OP, INPUT, PHP OUTPUT) byte-equal with the codec; with
;;       CORPUS, the fixture's OP/INPUT column pairs must equal the corpus lines.
;;   racket checks/codec-diff.rkt attrs-sql TEXT-CORPUS     MySQL script on stdout
;;   racket checks/codec-diff.rkt attrs TEXT-CORPUS MYSQL-ROWS UPDATE-ERRLINES
;;       codec-attrs: char_len byte_len trail_sp max_cp for utf8mb4 and utf8mb3, per
;;       string, against the MySQL rows; utf8mb3 bad_string iff MySQL refused the
;;       utf8mb3 copy with 1366.
;;   racket checks/codec-diff.rkt key-sql KEY-CORPUS        MySQL load + query script on stdout
;;   racket checks/codec-diff.rkt key KEY-CORPUS MYSQL-ROWS
;;       codec-key (G2-30b): per collation, one interner (one request); for every pair
;;       of `key` strings, text-key equality == MySQL `=` under a column of that
;;       collation; every `refuse:<code>` string fails in the codec with <code>.
;; Exit 0 when every case agrees, 1 on any mismatch (each printed), 2 on bad usage.
(require racket/list racket/string racket/file "../compiler/codec-ref.rkt")
(provide php-case-output text-corpus)

;; ---- PHP leg --------------------------------------------------------------
(define (tag v)
  (define type (cond [(exact-integer? v) "integer"] [(flonum? v) "double"] [(string? v) "string"]
                     [(eq? v 'null) "NULL"] [(boolean? v) "boolean"] [(parr? v) "array"]))
  (string-append type "|" (with-handlers ([exn:codec? (lambda (_) "ENC_FAIL")]) (php-json-encode v))))
(define (parse-rule r)
  (define m (regexp-match #px"^(\\w+)\\((.*)\\)$" r))
  (if m
      (cons (string->symbol (cadr m)) (parr-vals (php-json-decode (string-append "[" (caddr m) "]"))))
      (string->symbol r)))
(define (parr-vals a) (map cdr (parr-pairs a)))
;; PHP json_decode (object mode) for scalars/strings is the same value as assoc mode.
(define (php-case-output op in)
  (define p (string-split op ":" #:trim? #f))
  (with-handlers ([exn:codec? (lambda (e) (if (eq? (exn:codec-code e) 'invalid_cursor)
                                              (string-append "ERR|" (exn-message e))
                                              (string-append "ERR:" (symbol->string (exn:codec-code e)))))])
    (case (car p)
      [("ser")
       (define fmt (cadr p)) (define kind (string->symbol (caddr p)))
       (case kind
         [(decimal) (define s (string->number (cadddr p)))
                    (serialize fmt 'decimal (decode-literal (list 'decimal 18 s) in) s)]
         [(enum) (serialize fmt 'enum (php-json-decode in))]
         [else (serialize fmt kind (string->number in))])]
      [("text") (php-json-encode (php-json-decode in))]
      [("rule")
       (define v0 (if (string=? in "ABSENT") 'absent (php-json-decode in)))
       (define v (decode-apply (map parse-rule (cdr p)) v0))
       (if (eq? v 'absent) "absent" (tag v))]
      [("numeric") (let ([n (php-numeric (php-json-decode in))]) (if n (tag n) "NOT"))]
      [("json") (with-handlers ([exn:codec? (lambda (e) (if (eq? (exn:codec-code e) 'bad_json) "ERR" (raise e)))])
                  (tag (php-json-decode (hex->bytes in))))]
      [("cdec") (string-append "OK|" (tag (cursor-decode (php-json-decode in) (string-split (list-ref p 3) ",")
                                                         (cadr p) (if (string=? (caddr p) "-") #f (caddr p)))))]
      [("cenc")
       (cursor-encode (cadr p) (caddr p) (if (string=? (cadddr p) "-") #f (cadddr p))
                      (for/list ([cv (parr-vals (php-json-decode in))])
                        (define c (car (parr-vals cv))) (define v (cadr (parr-vals cv)))
                        (cons c (if (parr? v) (list 'datetime (parr-ref v "dt")) v))))]
      [else "BAD_OP"])))
(define (hex->bytes h)
  (apply bytes (for/list ([i (in-range 0 (string-length h) 2)]) (string->number (substring h i (+ i 2)) 16))))

(define (data-lines f)
  (filter (lambda (l) (not (or (string=? l "") (regexp-match? #rx"^#" l)))) (file->lines f)))

(define (php-leg fixtures corpus)
  (define bad 0)
  (define lines (data-lines fixtures))
  (when corpus
    (define want (data-lines corpus))
    (define got (for/list ([l lines]) (string-join (take (string-split l "\t" #:trim? #f) 2) "\t")))
    (unless (equal? want got)
      (printf "MISMATCH php: fixture cases differ from the corpus (~a vs ~a lines)\n" (length got) (length want))
      (set! bad (add1 bad))))
  (for ([l lines])
    (define f (string-split l "\t" #:trim? #f))
    (define got (php-case-output (car f) (cadr f)))
    (unless (equal? got (caddr f))
      (set! bad (add1 bad))
      (printf "MISMATCH php ~a ~a\n  php:   ~a\n  codec: ~a\n" (car f) (cadr f) (caddr f) got)))
  (printf "codec php leg: ~a cases, ~a mismatches\n" (length lines) bad)
  (if (zero? bad) 0 1))

;; ---- attrs leg (codec-attrs) ---------------------------------------------
;; (list label string) per corpus line.
(define (text-corpus f) (text-corpus-lines (data-lines f)))
(define (text-corpus-lines lines)
  (for/list ([l lines])
    (define c (string-split l "\t" #:trim? #f))
    (list (car c)
          (bytes->string/utf-8
           (apply bytes-append
                  (for/list ([part (string-split (cadr c) "+" #:trim? #f)])
                    (define m (regexp-match #px"^([0-9a-f]*)(?:\\*([0-9]+))?$" part))
                    (define b (hex->bytes (cadr m)))
                    (apply bytes-append (make-list (if (caddr m) (string->number (caddr m)) 1) b))))))))

(define (hex-of s) (apply string-append (for/list ([b (string->bytes/utf-8 s)]) (let ([h (number->string b 16)]) (if (< b 16) (string-append "0" h) h)))))

;; Lines 1..K of the UPDATE section are numbered so mysql --force's "at line N" names the row.
(define (attrs-sql corpus)
  (define cs (text-corpus corpus))
  (printf "CREATE DATABASE IF NOT EXISTS codec;\nUSE codec;\n")
  (printf "CREATE TABLE cs (id INT PRIMARY KEY, s4 LONGTEXT CHARACTER SET utf8mb4 COLLATE utf8mb4_bin NOT NULL, s3 LONGTEXT CHARACTER SET utf8mb3 COLLATE utf8mb3_general_ci NULL);\n")
  (printf "CREATE TABLE digits (d INT PRIMARY KEY);\nINSERT INTO digits VALUES (0),(1),(2),(3),(4),(5),(6),(7),(8),(9);\n")
  (printf "CREATE TABLE seq (n INT PRIMARY KEY);\n")
  (printf "INSERT INTO seq SELECT a.d + 10*b.d + 100*c.d + 1000*e.d + 10000*f.d + 1 FROM digits a, digits b, digits c, digits e, digits f;\n")
  (for ([c cs] [i (in-naturals 1)])
    (printf "INSERT INTO cs (id, s4) VALUES (~a, _utf8mb4 X'~a');\n" i (hex-of (cadr c)))))
(define (attrs-update-sql corpus)
  (printf "USE codec;\n")
  (for ([_ (text-corpus corpus)] [i (in-naturals 1)])
    (printf "UPDATE cs SET s3 = s4 WHERE id = ~a;\n" i)))
(define (attrs-query-sql)
  (define (cols c)
    (format "CHAR_LENGTH(~a), LENGTH(~a), CHAR_LENGTH(~a) - CHAR_LENGTH(TRIM(TRAILING ' ' FROM ~a)), IFNULL((SELECT MAX(CAST(CONV(HEX(CONVERT(SUBSTRING(cs.~a, seq.n, 1) USING utf32)), 16, 10) AS UNSIGNED)) FROM seq WHERE seq.n <= CHAR_LENGTH(cs.~a)), 0)"
            c c c c c c))
  (printf "USE codec;\nSELECT id, ~a, ~a FROM cs ORDER BY id;\n" (cols "s4") (cols "s3")))

(define (attrs-leg corpus rows-file errlines-file)
  (define cs (text-corpus corpus))
  ;; mysql --force: "ERROR 1366 (HY000) at line N: ..." where line N is UPDATE row N-1 (line 1 is USE).
  (define refused
    (for/hash ([l (file->lines errlines-file)]
               #:when (regexp-match? #px"^ERROR [0-9]+ .* at line [0-9]+" l))
      (define m (regexp-match #px"^ERROR ([0-9]+) .* at line ([0-9]+)" l))
      (values (sub1 (string->number (caddr m))) (string->number (cadr m)))))
  (define rows (for/list ([l (file->lines rows-file)] #:unless (string=? l "")) (string-split l "\t" #:trim? #f)))
  (define bad 0)
  (define (miss fmt . a) (set! bad (add1 bad)) (apply printf (string-append "MISMATCH attrs " fmt "\n") a))
  (unless (= (length rows) (length cs)) (miss "row count ~a vs corpus ~a" (length rows) (length cs)))
  (for ([c cs] [row rows] [i (in-naturals 1)])
    (define label (car c)) (define s (cadr c))
    (define (num x) (if (equal? x "NULL") 'null (string->number x)))
    (define my4 (map num (take (cdr row) 4)))
    (define my3 (map num (drop (cdr row) 4)))
    (define a4 (text-attrs s 'utf8mb4))
    (define cd4 (list (tattrs-char-len a4) (tattrs-byte-len a4) (tattrs-trail-sp a4) (tattrs-max-cp a4)))
    (unless (equal? (string->number (car row)) i) (miss "~a: row id ~a" label (car row)))
    (unless (equal? cd4 my4) (miss "~a utf8mb4 (char_len byte_len trail_sp max_cp): mysql ~a codec ~a" label my4 cd4))
    (define a3 (with-handlers ([exn:codec? (lambda (e) (exn:codec-code e))]) (text-attrs s 'utf8mb3)))
    (cond
      [(symbol? a3)
       (unless (and (eq? a3 'bad_string) (eqv? (hash-ref refused i #f) 1366) (andmap (lambda (x) (eq? x 'null)) (take my3 3)))
         (miss "~a utf8mb3: codec ~a, mysql refused=~a row ~a" label a3 (hash-ref refused i #f) my3))]
      [else
       (define cd3 (list (tattrs-char-len a3) (tattrs-byte-len a3) (tattrs-trail-sp a3) (tattrs-max-cp a3)))
       (when (hash-ref refused i #f) (miss "~a utf8mb3: mysql refused with ~a, codec accepts" label (hash-ref refused i #f)))
       (unless (equal? cd3 my3) (miss "~a utf8mb3 (char_len byte_len trail_sp max_cp): mysql ~a codec ~a" label my3 cd3))]))
  (printf "codec attrs leg: ~a strings x 2 charsets, ~a mismatches\n" (length cs) bad)
  (if (zero? bad) 0 1))

;; ---- key leg (codec-key, G2-30b) -----------------------------------------
;; (list collation label string expect) per corpus line; expect is 'key or the refusal code.
(define (key-corpus f)
  (for/list ([l (data-lines f)])
    (define c (string-split l "\t" #:trim? #f))
    (unless (= (length c) 4) (error 'codec-diff "key corpus: bad line ~s" l))
    (define s (cadr (car (text-corpus-lines (list (string-append (cadr c) "\t" (caddr c)))))))
    (list (string->symbol (car c)) (cadr c) s
          (if (string=? (cadddr c) "key") 'key
              (let ([m (regexp-match #px"^refuse:(\\w+)$" (cadddr c))])
                (unless m (error 'codec-diff "key corpus: bad expect ~s" (cadddr c)))
                (string->symbol (cadr m)))))))
(define (key-collations kc) (remove-duplicates (map car kc)))
;; ids are corpus line numbers (1-based) of the `key` strings.
(define (key-strings kc coll)
  (for/list ([e kc] [i (in-naturals 1)] #:when (and (eq? (car e) coll) (eq? (cadddr e) 'key)))
    (list i (cadr e) (caddr e))))
(define (charset-of coll)
  (define n (symbol->string coll))
  (cond [(regexp-match? #rx"^utf8mb3_" n) "utf8mb3"] [(regexp-match? #rx"^utf8mb4_" n) "utf8mb4"]
        [(regexp-match? #rx"^latin1_" n) "latin1"] [else (error 'codec-diff "charset of ~a" coll)]))

(define (key-sql corpus)
  (define kc (key-corpus corpus))
  (printf "CREATE DATABASE IF NOT EXISTS codec_key;\nUSE codec_key;\n")
  (for ([coll (key-collations kc)])
    (printf "CREATE TABLE k_~a (id INT PRIMARY KEY, s VARCHAR(255) CHARACTER SET ~a COLLATE ~a NOT NULL);\n"
            coll (charset-of coll) coll)
    (for ([e (key-strings kc coll)])
      (printf "INSERT INTO k_~a VALUES (~a, _utf8mb4 X'~a');\n" coll (car e) (hex-of (caddr e)))))
  (for ([coll (key-collations kc)])
    (printf "SELECT '~a', a.id, b.id, a.s = b.s FROM k_~a a JOIN k_~a b ON a.id < b.id ORDER BY a.id, b.id;\n"
            coll coll coll)))

(define (key-leg corpus rows-file)
  (define kc (key-corpus corpus))
  (define bad 0)
  (define (miss fmt . a) (set! bad (add1 bad)) (apply printf (string-append "MISMATCH key " fmt "\n") a))
  (define rows
    (for/hash ([l (file->lines rows-file)] #:unless (string=? l ""))
      (define f (string-split l "\t" #:trim? #f))
      (values (list (string->symbol (car f)) (string->number (cadr f)) (string->number (caddr f)))
              (string->number (cadddr f)))))
  (define npairs 0)
  (for ([coll (key-collations kc)])
    (define ki (make-key-interner))
    (define ks
      (for/list ([e (key-strings kc coll)])
        (list (car e) (cadr e)
              (with-handlers ([exn:codec? (lambda (x) (miss "~a ~a: codec refuses an in-domain string (~a: ~a)"
                                                            coll (cadr e) (exn:codec-code x) (exn-message x)) #f)])
                (text-key (caddr e) coll ki)))))
    (define eqs 0)
    (for* ([a ks] [b ks] #:when (< (car a) (car b)))
      (set! npairs (add1 npairs))
      (define my (hash-ref rows (list coll (car a) (car b)) #f))
      (define cd (and (caddr a) (caddr b) (if (= (caddr a) (caddr b)) 1 0)))
      (when (eqv? my 1) (set! eqs (add1 eqs)))
      (cond [(not my) (miss "~a ~a/~a: no MySQL row" coll (cadr a) (cadr b))]
            [(not cd) (void)]
            [(not (= my cd)) (miss "~a ~s/~s: mysql = ~a, codec key equal ~a" coll (cadr a) (cadr b) my cd)]))
    (printf "codec key leg: ~a: ~a strings, ~a equal pairs under MySQL\n" coll (length ks) eqs)
    (for ([e kc] #:when (and (eq? (car e) coll) (not (eq? (cadddr e) 'key))))
      (define got (with-handlers ([exn:codec? exn:codec-code]) (text-key (caddr e) coll ki) 'accepted))
      (unless (eq? got (cadddr e)) (miss "~a ~a: expected refusal ~a, codec ~a" coll (cadr e) (cadddr e) got))))
  (unless (= npairs (hash-count rows)) (miss "MySQL rows ~a vs corpus pairs ~a" (hash-count rows) npairs))
  (printf "codec key leg: ~a pairs over ~a collations, ~a mismatches\n" npairs (length (key-collations kc)) bad)
  (if (zero? bad) 0 1))

(module+ main
  (define args (vector->list (current-command-line-arguments)))
  (exit
   (match-args args)))
(define (match-args args)
  (cond
    [(and (pair? args) (equal? (car args) "php") (<= 2 (length args) 3))
     (php-leg (cadr args) (and (= (length args) 3) (caddr args)))]
    [(and (= (length args) 2) (equal? (car args) "attrs-sql")) (attrs-sql (cadr args)) 0]
    [(and (= (length args) 2) (equal? (car args) "attrs-update-sql")) (attrs-update-sql (cadr args)) 0]
    [(and (= (length args) 1) (equal? (car args) "attrs-query-sql")) (attrs-query-sql) 0]
    [(and (= (length args) 4) (equal? (car args) "attrs")) (attrs-leg (cadr args) (caddr args) (cadddr args))]
    [(and (= (length args) 2) (equal? (car args) "key-sql")) (key-sql (cadr args)) 0]
    [(and (= (length args) 3) (equal? (car args) "key")) (key-leg (cadr args) (caddr args))]
    [else (eprintf "usage: codec-diff.rkt php FIXTURES [CORPUS] | attrs-sql C | attrs-update-sql C | attrs-query-sql | attrs C ROWS ERRS | key-sql K | key K ROWS\n") 2]))
