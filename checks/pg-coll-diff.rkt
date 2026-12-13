#lang racket/base
;; pg-coll-diff (G2-22b′; untrusted harness of the collation legs of checks/check-postgres.sh).
;;
;;   racket checks/pg-coll-diff.rkt SCHEMA QUERIES CORPUS OUT-DIR DB Q-PG-RUNNER [LEG ...]
;;
;; LEG is total, order, corpus or dup (default: all four). Runs psql (PGHOST/PGPORT/PGOPTIONS from the
;; caller, S0-pg) against database DB, which the caller created empty. The expected side comes from
;; q-coll (coll-key, coll-compare) and q-interp under Q-conc (run-q-conc) ONLY: never from
;; compiler/coll-pg.rkt, whose generated functions are what is checked (the encoding below is this
;; harness's own). Legs:
;;   total   the generated key functions (loaded by the corpus schema's DDL, which uses all six q-coll
;;           collations) against q-coll coll-key, for every collation and every code point PostgreSQL
;;           text can hold in U+0001..U+FFFF (63,487: U+0000 and the 2,048 surrogates cannot occur in
;;           PG text), and every string of the collation corpus: PG's key equals coll-key encoded
;;           (weight unit w -> U+10000+w) where q-coll has a key, and PG raises 22021 exactly where
;;           q-coll raises (fail closed);
;;   order   per collation, the strings "a", "a"+c for every no_ctl code point c in the domain
;;           (ascii_alnum for an `ascii` collation, whose coll-compare needs it) and the corpus's no_ctl
;;           strings: PostgreSQL's ORDER BY key COLLATE "C" is a linear extension of coll-compare
;;           (every adjacent pair has coll-compare <= 0), the order G2-24′ may use on no_ctl text;
;;   corpus  the collation corpus (CORPUS's seed and cases, QUERIES over SCHEMA): Q-conc == PostgreSQL.
;;           A collated (non-opaque_store) output cell is compared modulo key_c (the representative of
;;           a key class under DISTINCT, GROUP BY or a fixpoint is unspecified, G2-DESIGN §3.5); a
;;           query with no dedupe is also compared raw;
;;   dup     each CORPUS dup inserts two rows into a table keyed on a collated column; Q-conc decides
;;           whether their keys are equal (expected 23505 on <table>_pkey) or not (ok), and the
;;           table's primary key is on the generated <col>__k.
;; Prints PASS lines and one MISMATCH line per difference; exits 0 (all equal), 1 (a MISMATCH) or 2.
(require racket/list racket/string racket/port racket/file racket/match json
         "../compiler/q-schema.rkt" "../compiler/q-coll.rkt"
         (only-in "../compiler/q-dom.rkt" run-q-conc)
         (only-in "../compiler/q-core.rkt" infer-q-schema)
         (only-in "../compiler/q-compiler.rkt" compile-queries elaborate-query-entry))

(define (fail fmt . a) (eprintf "pg-coll-diff: ~a\n" (apply format fmt a)) (exit 2))

(define-values (schema-path queries-path corpus-path out db runner legs)
  (let ([v (vector->list (current-command-line-arguments))])
    (unless (>= (length v) 6) (fail "usage: pg-coll-diff.rkt SCHEMA QUERIES CORPUS OUT-DIR DB Q-PG-RUNNER [LEG ...]"))
    (define legs (if (> (length v) 6) (map string->symbol (drop v 6)) '(total order corpus dup)))
    (for ([l legs]) (unless (memq l '(total order corpus dup)) (fail "unknown leg ~a" l)))
    (apply values (append (take v 6) (list legs)))))

(make-directory* out)
(define psql (or (find-executable-path "psql") (fail "no psql on PATH")))
(define mismatches 0)
(define (mismatch fmt . a) (set! mismatches (add1 mismatches)) (printf "MISMATCH ~a\n" (apply format fmt a)))

;; run a program; (values rc stdout stderr)
(define (run prog . args)
  (define-values (p o i e) (apply subprocess #f #f #f prog args))
  (close-output-port i)
  (define out-s (port->string o #:close? #t))
  (define err-s (port->string e #:close? #t))
  (subprocess-wait p)
  (values (subprocess-status p) out-s err-s))
(define (psql-args . more) (append (list "-X" "-q" "-A" "-t" "-F" "\t" "-v" "ON_ERROR_STOP=1" "-d" db) more))
(define (psql-file f) (apply run psql (psql-args "-f" (path->string (path->complete-path f)))))
(define (psql-must-file f what)
  (define-values (rc o e) (psql-file f))
  (unless (zero? rc) (fail "~a: psql rc=~a: ~a" what rc (car (append (string-split e "\n") '(""))))))
(define (write-file name s) (define p (build-path out name)) (call-with-output-file p #:exists 'replace (lambda (o) (write-string s o))) p)
(define (lines s) (filter (lambda (l) (not (string=? l ""))) (string-split s "\n")))

(define (hex bs) (string-append* (for/list ([b bs]) (string-append (if (< b 16) "0" "") (number->string b 16)))))
(define (sql-lit s) (string-append "'" (string-replace s "'" "''") "'"))
;; COPY text-format escaping
(define (copy-esc s)
  (string-replace (string-replace (string-replace (string-replace s "\\" "\\\\") "\t" "\\t") "\n" "\\n") "\r" "\\r"))

;; this harness's own encoding of a coll-key: each weight unit w (coll-width bytes) -> U+10000 + w
(define (encode name kb)
  (define w (coll-width (coll-named name)))
  (list->string (for/list ([i (in-range 0 (bytes-length kb) w)])
                  (integer->char (+ #x10000 (for/fold ([n 0]) ([b (in-bytes (subbytes kb i (+ i w)))]) (+ (* n 256) b)))))))
(define (key-or-false name s) (with-handlers ([exn:fail? (lambda (_) #f)]) (coll-key name s)))

(define schema (load-q-schema schema-path))
(define corpus (call-with-input-file corpus-path read-json))
(define seed (for/hash ([(k v) (in-hash (hash-ref corpus 'seed))]) (values (symbol->string k) v)))
(define cases (hash-ref corpus 'cases))
(define dups (hash-ref corpus 'dups '()))
(define (jnull v) (if (eq? v (json-null)) 'null v))
(define seed-db (for/hash ([(t rows) (in-hash seed)]) (values t (for/list ([r rows]) (map jnull r)))))

;; every string of the corpus: seed cells, case parameters, dup rows
(define corpus-strings
  (remove-duplicates
   (filter string?
           (append (append* (append* (hash-values seed)))
                   (for*/list ([c cases] [p (cadr c)]) (caddr p))
                   (append* (append* (map cadr dups)))))))

;; ---- schema and seed (every leg needs the functions; corpus and dup need the tables) ----------
(void (compile-queries schema-path queries-path out))
(psql-must-file (build-path out "schema_pg.sql") "load the collation corpus schema")
(define fns
  (lines (let-values ([(rc o e) (apply run psql (psql-args "-c" "SELECT proname FROM pg_proc WHERE proname LIKE 'fg\\_key\\_%' ORDER BY 1"))]) o)))
(unless (equal? fns (sort (map (lambda (c) (format "fg_key_~a" c)) collation-names) string<?))
  (fail "the corpus schema does not create one key function per q-coll collation: ~s" fns))

(define (seed-sql)
  (string-append*
   (for*/list ([tb (q-schema-tables schema)] [row (hash-ref seed-db (q-table-name tb) '())])
     (format "INSERT INTO ~a (~a) VALUES (~a);\n" (q-table-name tb)
             (string-join (map q-col-name (q-table-cols tb)) ", ")
             (string-join (for/list ([v row]) (cond [(eq? v 'null) "NULL"] [(string? v) (sql-lit v)] [else (format "~a" v)])) ", ")))))

;; ---- total ------------------------------------------------------------------------------------
(define (leg-total)
  (define cps (for/list ([cp (in-range 1 #x10000)] #:unless (<= #xD800 cp #xDFFF)) cp))
  (define rows
    (for*/list ([c collation-names] [cp cps])
      (define k (key-or-false c (string (integer->char cp))))
      (format "~a\t~a\t~a\n" c cp (if k (encode c k) "\\N"))))
  (define srows
    (for*/list ([c collation-names] [s corpus-strings])
      (define k (key-or-false c s))
      (format "~a\t~a\t~a\n" c (copy-esc s) (if k (encode c k) "\\N"))))
  (define f1 (write-file "total-cp.tsv" (string-append* rows)))
  (define f2 (write-file "total-str.tsv" (string-append* srows)))
  (define sql
    (string-append
     "CREATE TABLE fgx_cp (coll text, cp int, k text);\n"
     "CREATE TABLE fgx_str (coll text, s text, k text);\n"
     (format "\\copy fgx_cp FROM '~a'\n" (path->string (path->complete-path f1)))
     (format "\\copy fgx_str FROM '~a'\n" (path->string (path->complete-path f2)))))
  (psql-must-file (write-file "total-load.sql" sql) "load the total cross-check tables")
  (for ([c collation-names])
    (define fn (format "fg_key_~a" c))
    (define q
      (string-append
       (format "SELECT 'cp U+' || upper(to_hex(cp)) FROM fgx_cp WHERE coll = '~a' AND k IS NOT NULL AND ~a(chr(cp)) IS DISTINCT FROM k;\n" c fn)
       (format "SELECT 'str ' || s FROM fgx_str WHERE coll = '~a' AND k IS NOT NULL AND ~a(s) IS DISTINCT FROM k;\n" c fn)
       (format (string-append
                "CREATE FUNCTION pg_temp.open_~a() RETURNS SETOF text LANGUAGE plpgsql AS $f$\n"
                "DECLARE r record;\n"
                "BEGIN\n"
                "  FOR r IN SELECT 'cp U+' || upper(to_hex(cp)) AS l, chr(cp) AS s FROM fgx_cp WHERE coll = '~a' AND k IS NULL\n"
                "           UNION ALL SELECT 'str ' || s, s FROM fgx_str WHERE coll = '~a' AND k IS NULL LOOP\n"
                "    BEGIN PERFORM ~a(r.s); RETURN NEXT r.l || ' does not fail closed';\n"
                "    EXCEPTION WHEN SQLSTATE '22021' THEN NULL; END;\n"
                "  END LOOP;\n"
                "END $f$;\n"
                "SELECT * FROM pg_temp.open_~a();\n") c c c fn c)))
    (define-values (rc o e) (psql-file (write-file (format "total-~a.sql" c) q)))
    (cond
      [(not (zero? rc)) (mismatch "key ~a: PostgreSQL raised: ~a" c (car (append (string-split e "\n") '(""))))]
      [else (for ([l (lines o)]) (mismatch "key ~a ~a" c l))])
    (define nk (for/sum ([cp cps]) (if (key-or-false c (string (integer->char cp))) 1 0)))
    (printf "total: ~a: ~a code points with a key, ~a fail closed (of ~a), ~a corpus strings\n"
            c nk (- (length cps) nk) (length cps) (length corpus-strings))))

;; ---- order ------------------------------------------------------------------------------------
(define (no-ctl? s) (for/and ([ch (in-string s)]) (char>=? ch #\space)))
(define (leg-order)
  (for ([c collation-names])
    (define cl (coll-named c))
    (define ascii? (eq? (coll-kind cl) 'ascii))
    (define cands
      (remove-duplicates
       (append (list "a")
               (for/list ([cp (in-range #x20 #x10000)] #:unless (<= #xD800 cp #xDFFF)) (string #\a (integer->char cp)))
               (filter no-ctl? corpus-strings))))
    ;; a string is ordered by coll-compare when coll-compare accepts it (domain, ascii_alnum)
    (define ss (filter (lambda (s) (with-handlers ([exn:fail? (lambda (_) #f)]) (coll-compare c s s) #t)) cands))
    (define f (write-file (format "order-~a.tsv" c)
                          (string-append* (for/list ([s ss] [i (in-naturals)]) (format "~a\t~a\n" i (copy-esc s))))))
    (define-values (rc o e)
      (psql-file (write-file (format "order-~a.sql" c)
                             (string-append
                              (format "CREATE TABLE fgx_ord_~a (i int, s text);\n" c)
                              (format "\\copy fgx_ord_~a FROM '~a'\n" c (path->string (path->complete-path f)))
                              (format "SELECT i FROM fgx_ord_~a ORDER BY fg_key_~a(s) COLLATE \"C\", i;\n" c c)))))
    (cond
      [(not (zero? rc)) (mismatch "order ~a: PostgreSQL raised: ~a" c (car (append (string-split e "\n") '(""))))]
      [else
       (define v (list->vector ss))
       (define order (map (lambda (l) (vector-ref v (string->number l))) (lines o)))
       (unless (= (length order) (length ss)) (mismatch "order ~a: ~a rows, expected ~a" c (length order) (length ss)))
       (define bad
         (for/list ([a order] [b (if (null? order) '() (cdr order))] #:when (> (coll-compare c a b) 0)) (cons a b)))
       (for ([p (take bad (min 5 (length bad)))]) (mismatch "order ~a: ~s sorts before ~s" c (car p) (cdr p)))
       (printf "order: ~a: ~a strings (~a), ~a adjacent pairs out of coll-compare order\n"
               c (length ss) (if ascii? "ascii_alnum" "no_ctl") (length bad))])))

;; ---- corpus -----------------------------------------------------------------------------------
(define (dedupe-free? ast)
  (let walk ([x ast])
    (cond [(pair? x) (and (not (member (car x) '("distinct" "group-sum" "fixpoint" distinct group-sum fixpoint)))
                          (andmap walk x))]
          [else #t])))
(define (cell->string v) (cond [(eq? v 'null) "\\N"] [(boolean? v) (if v "t" "f")] [else (format "~a" v)]))
(define (norm-cell col s)
  (define c (type-collation (q-col-type col)))
  (if (and c (not (memq 'opaque_store (q-col-domains col))) (not (string=? s "\\N")))
      (let ([k (key-or-false c s)]) (if k (string-append "K:" (hex k)) (string-append "OUTSIDE:" s)))
      s))
(define (case-label ps)
  (if (null? ps) "none" (string-join (for/list ([p ps]) (format "~a=~a" (car p) (caddr p))) ",")))

(define (leg-corpus)
  (psql-must-file (write-file "seed.sql" (seed-sql)) "seed the collation corpus")
  (define entries (hash-ref (call-with-input-file queries-path read-json) 'queries))
  (define asts (for/hash ([e entries]) (values (hash-ref e 'name) (cons (or (hash-ref e 'opt #f) (elaborate-query-entry e schema))
                                                                         (hash-ref e 'params '())))))
  (write-file "plan.tsv"
              (string-append*
               (for/list ([tc cases])
                 (define ps (cadr tc))
                 (string-append (string-join (append (list (car tc) (case-label ps) (number->string (length ps)))
                                                     (for/list ([p ps]) (format "~a:~a" (cadr p) (caddr p))))
                                             "\t")
                                "\n"))))
  (define-values (rc o e)
    (run runner (format "host=~a port=~a dbname=~a" (getenv "PGHOST") (getenv "PGPORT") db)
         (path->string (build-path out "queries_pg.sql")) (path->string (build-path out "plan.tsv"))))
  (unless (zero? rc) (fail "q_pg_runner rc=~a: ~a" rc e))
  ;; PG blocks: CASE line -> rows
  (define got
    (let loop ([ls (string-split o "\n")] [acc '()])
      (match ls
        ['() (reverse acc)]
        [(cons (regexp #rx"^CASE ") rest)
         (define-values (rows tail) (splitf-at rest (lambda (l) (not (string=? l "END")))))
         (when (null? tail) (fail "q_pg_runner output: CASE without END"))
         (loop (cdr tail) (cons (cons (car ls) rows) acc))]
        [(cons "" rest) (loop rest acc)]
        [(cons l _) (fail "q_pg_runner output: unexpected line ~s" l)])))
  (unless (= (length got) (length cases)) (fail "q_pg_runner printed ~a cases, the plan has ~a" (length got) (length cases)))
  (define nexact 0)
  (for ([tc cases] [g got])
    (define name (car tc))
    (define ps (cadr tc))
    (define label (format "CASE ~a ~a" name (case-label ps)))
    (unless (string=? (car g) label) (fail "q_pg_runner case order: ~s, expected ~s" (car g) label))
    (define a (hash-ref asts name))
    (define ast (car a))
    (define cols (infer-q-schema ast schema (cdr a)))
    (define exp-raw (for/list ([r (run-q-conc ast seed-db schema (for/hash ([p ps]) (values (car p) (caddr p))))])
                      (map cell->string r)))
    (define got-raw (for/list ([l (cdr g)]) (regexp-split #rx"[|]" l)))
    (define (norm rows) (sort (for/list ([r rows]) (string-join (map norm-cell cols r) "|")) string<?))
    (define (raw rows) (sort (map (lambda (r) (string-join r "|")) rows) string<?))
    (unless (equal? (norm exp-raw) (norm got-raw))
      (mismatch "corpus ~a ~a: Q-conc ~s, PostgreSQL ~s (modulo key_c)" name (case-label ps) (norm exp-raw) (norm got-raw)))
    (when (dedupe-free? ast)
      (set! nexact (add1 nexact))
      (unless (equal? (raw exp-raw) (raw got-raw))
        (mismatch "corpus ~a ~a: Q-conc ~s, PostgreSQL ~s (raw)" name (case-label ps) (raw exp-raw) (raw got-raw)))))
  (printf "corpus: ~a cases compared modulo key_c, ~a of them also raw\n" (length cases) nexact))

;; ---- dup --------------------------------------------------------------------------------------
(define (leg-dup)
  (define probes
    (for/list ([d dups] [i (in-naturals)])
      (define tname (car d))
      (define tb (schema-table schema tname))
      (define pk (or (findf q-col-pk? (q-table-cols tb)) (fail "dup table ~a has no primary key" tname)))
      (define pki (table-col-index tb (q-col-name pk)))
      (define rows (map (lambda (r) (map jnull r)) (cadr d)))
      (define same?
        (pair? (run-q-conc `(filter (= ,(q-col-name pk) (param "v" "text")) (scan ,tname))
                           (hash tname (list (car rows))) schema (hash "v" (list-ref (cadr rows) pki)))))
      (list i tname (q-col-name pk)
            (format "INSERT INTO ~a (~a) VALUES ~a" tname (string-join (map q-col-name (q-table-cols tb)) ", ")
                    (string-join (for/list ([r rows])
                                   (format "(~a)" (string-join (for/list ([v r]) (if (string? v) (sql-lit v) (format "~a" v))) ", ")))
                                 ", "))
            (if same? (format "23505 ~a_pkey" tname) "ok"))))
  (define sql
    (string-append
     "BEGIN;\n"
     "CREATE FUNCTION pg_temp.dup(stmt text) RETURNS text LANGUAGE plpgsql AS $f$\n"
     "DECLARE c text;\n"
     "BEGIN\n"
     "  BEGIN EXECUTE stmt; RAISE SQLSTATE 'P0099';\n"
     "  EXCEPTION WHEN SQLSTATE 'P0099' THEN RETURN 'ok'; END;\n"
     "EXCEPTION WHEN OTHERS THEN\n"
     "  GET STACKED DIAGNOSTICS c = CONSTRAINT_NAME;\n"
     "  RETURN SQLSTATE || ' ' || coalesce(nullif(c, ''), '-');\n"
     "END $f$;\n"
     (string-append* (for/list ([p probes]) (format "SELECT pg_temp.dup($p$~a$p$);\n" (fourth p))))
     "ROLLBACK;\n"
     (string-append* (for/list ([t (remove-duplicates (map second probes))])
                       (format "SELECT '~a ' || string_agg(a.attname, ',') FROM pg_constraint c JOIN pg_attribute a ON a.attrelid = c.conrelid AND a.attnum = ANY (c.conkey) WHERE c.contype = 'p' AND c.conrelid = '~a'::regclass;\n" t t)))))
  (define-values (rc o e) (psql-file (write-file "dup.sql" sql)))
  (unless (zero? rc) (fail "dup: psql rc=~a: ~a" rc e))
  (define ls (lines o))
  (define tabs (remove-duplicates (map second probes)))
  (unless (= (length ls) (+ (length probes) (length tabs))) (fail "dup: unexpected psql output ~s" ls))
  (for ([p probes] [l ls])
    (unless (string=? l (fifth p)) (mismatch "dup ~a ~a: expected ~a (Q-conc), PostgreSQL ~a" (second p) (fourth p) (fifth p) l)))
  (for ([t tabs] [l (drop ls (length probes))])
    (define pkc (third (findf (lambda (p) (equal? (second p) t)) probes)))
    (unless (string=? l (format "~a ~a__k" t pkc)) (mismatch "dup ~a: the primary key is on ~a, not ~a__k" t l pkc)))
  (printf "dup: ~a cases (~a expect 23505), primary keys on the key column\n"
          (length probes) (count (lambda (p) (regexp-match? #rx"^23505" (fifth p))) probes)))

(for ([l '(total order dup corpus)] #:when (memq l legs))
  (case l [(total) (leg-total)] [(order) (leg-order)] [(corpus) (leg-corpus)] [(dup) (leg-dup)]))
(cond
  [(zero? mismatches) (printf "PASS pg-coll-diff: ~a\n" (string-join (map symbol->string legs) " ")) (exit 0)]
  [else (printf "FAIL pg-coll-diff: ~a mismatches\n" mismatches) (exit 1)])
