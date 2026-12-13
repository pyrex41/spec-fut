#lang racket/base
;; coll-pg (G2-22b′; G2-DAG-PG row G2-22b′, G2-DESIGN §3.3 "PG emulation" per erratum E-12): the
;; PostgreSQL face of q-coll's key_c. For each q-coll collation c it generates
;;   fg_key_<c>(text) RETURNS text IMMUTABLE STRICT PARALLEL SAFE
;; from q-coll ITSELF (coll-char-weight, the per-character weight q-coll's coll-key concatenates, and
;; coll-pad?), never from a second reading of compiler/collation/*.tbl: there is one key function
;; (Critic C8), and this module only compiles it to SQL.
;;
;; Encoding (the task's choice, measured by the cross-check): a character of weight w (its weight bytes
;; read big-endian; every weight of one collation has the same width) becomes the code point
;; U+10000 + w. Every weight is at most U+FFFF (the tables are BMP), so the key is a string of 4-byte
;; UTF-8 sequences in U+10000..U+1FFFF: byte order under COLLATE "C" is weight-sequence order, and key
;; equality is coll-key equality. PAD collations strip trailing U+0020 first (rtrim(x, ' ')), as
;; coll-key does. A character outside the collation's domain (q-coll raises) makes the function raise
;; SQLSTATE 22021 (character_not_in_repertoire): fail closed, never a guess. U+0000 and the surrogates
;; D800..DFFF cannot occur in PostgreSQL text and get no entry.
;;
;; tcb-report class: checked.
;;   differential  checks/check-postgres.sh, through checks/pg-coll-diff.rkt (untrusted): the TOTAL
;;                 cross-check (every function, every representable BMP code point: PG's key equals
;;                 q-coll coll-key encoded by the harness, PG raises exactly where q-coll does), every
;;                 collation-corpus string, ordering agreement with coll-compare on no_ctl strings,
;;                 and the collation corpus Q-conc == PG.
;;   mutant        checks/mutants/CP-1.patch: one perturbed entry in the generated function.
(require racket/string racket/list "q-coll.rkt")
(provide pg-key-function-name pg-key-call pg-key-function-sql pg-key-functions-sql pg-key-base)

;; the offset of the encoding: weight w is the code point pg-key-base + w
(define pg-key-base #x10000)

(define (coll-sym c) (if (string? c) (string->symbol c) c))

(define (pg-key-function-name coll)
  (format "fg_key_~a" (coll-name (coll-named (coll-sym coll)))))

;; the SQL expression of coll's key of the SQL expression e
(define (pg-key-call coll e) (format "~a(~a)" (pg-key-function-name coll) e))

;; The weight of code point cp under coll as an integer, or -1 outside the collation's domain.
(define (weight-of name cp)
  (if (or (= cp 0) (<= #xD800 cp #xDFFF))
      -1
      (with-handlers ([exn:fail? (lambda (_) -1)])
        (for/fold ([n 0]) ([b (in-bytes (coll-char-weight name (integer->char cp)))]) (+ (* n 256) b)))))

(define (pg-key-function-sql coll)
  (define c (coll-named (coll-sym coll)))
  (define name (coll-name c))
  (define fn (pg-key-function-name name))
  (define ws (for/list ([cp (in-range 0 #x10000)]) (weight-of name cp)))
  (for ([w ws] #:when (> w #xFFFF))
    (error 'coll-pg "~a: a weight above U+FFFF does not fit the encoding" name))
  (string-append
   "CREATE OR REPLACE FUNCTION " fn "(x text) RETURNS text\n"
   "LANGUAGE plpgsql IMMUTABLE STRICT PARALLEL SAFE AS $fg$\n"
   "DECLARE k text; bad bigint;\n"
   "BEGIN\n"
   "  SELECT string_agg(chr(" (number->string pg-key-base) " + s.w), '' ORDER BY t.i),\n"
   "         min(t.i) FILTER (WHERE s.w IS NULL OR s.w < 0)\n"
   "    INTO k, bad\n"
   "    FROM unnest(string_to_array(" (if (coll-pad? c) "rtrim(x, ' ')" "x") ", NULL)) WITH ORDINALITY AS t(c, i),\n"
   "         LATERAL (SELECT ('{" (string-join (map number->string ws) ",") "}'::int[])[ascii(t.c) + 1] AS w) AS s;\n"
   "  IF bad IS NOT NULL THEN\n"
   "    RAISE EXCEPTION '" fn ": character % is outside the collation domain', bad USING ERRCODE = '22021';\n"
   "  END IF;\n"
   "  RETURN coalesce(k, '');\n"
   "END\n"
   "$fg$;\n"))

;; the functions of the given collations, each once, in name order
(define (pg-key-functions-sql colls)
  (apply string-append
         (map pg-key-function-sql
              (sort (remove-duplicates (map (lambda (c) (coll-name (coll-named (coll-sym c)))) colls))
                    symbol<?))))

(module+ test
  (require rackunit)
  (define g (pg-key-function-sql 'utf8mb3_general_ci))
  ;; 1. Shape: IMMUTABLE STRICT PARALLEL SAFE, PAD rtrims U+0020 only, fails closed with 22021.
  (check-regexp-match #rx"^CREATE OR REPLACE FUNCTION fg_key_utf8mb3_general_ci\\(x text\\) RETURNS text\n" g)
  (check-regexp-match #rx"IMMUTABLE STRICT PARALLEL SAFE" g)
  (check-regexp-match #rx"rtrim\\(x, ' '\\)" g)
  (check-regexp-match #rx"ERRCODE = '22021'" g)
  ;; NO PAD (0900_ai_ci) keys x itself
  (check-false (regexp-match? #rx"rtrim" (pg-key-function-sql "utf8mb4_0900_ai_ci")))
  ;; 2. The array is q-coll's weights: 65,536 entries; 'a' and 'A' share general_ci's weight 0x41;
  ;;    U+0000 and a surrogate are -1; an `ascii` collation's array is -1 outside U+0020..U+007E.
  (define (arr sql)
    (map string->number (string-split (cadr (regexp-match #rx"'{([^}]*)}'" sql)) ",")))
  (define a (arr g))
  (check-equal? (length a) 65536)
  (check-equal? (list-ref a #x61) #x41)
  (check-equal? (list-ref a #x41) #x41)
  (check-equal? (list-ref a 0) -1)
  (check-equal? (list-ref a #xD800) -1)
  (define u (arr (pg-key-function-sql 'utf8mb4_unicode_ci)))
  (check-equal? (list-ref u #x41) #x61)
  (check-equal? (list-ref u #x1F) -1)
  (check-equal? (list-ref u #x7F) -1)
  (check-equal? (list-ref u #xE9) -1)
  ;; 3. Names, calls, and one function per collation in name order.
  (check-equal? (pg-key-call "latin1_swedish_ci" "t.c") "fg_key_latin1_swedish_ci(t.c)")
  (check-exn #rx"unknown collation" (lambda () (pg-key-function-name 'utf8mb4_general_ci)))
  (define two (pg-key-functions-sql '(utf8mb3_bin "latin1_swedish_ci" utf8mb3_bin)))
  (check-equal? (map cadr (regexp-match* #rx"FUNCTION (fg_key_[a-z0-9_]+)" two #:match-select values))
                '("fg_key_latin1_swedish_ci" "fg_key_utf8mb3_bin")))
