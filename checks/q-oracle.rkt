#lang racket
(require json
         racket/match
         racket/string
         racket/list
         "../compiler/q-schema.rkt"
         (only-in "../compiler/q-dom.rkt" run-q-conc)
         "../compiler/q-compiler.rkt")

;; Shared seeded multi-tenant + cyclic/diamond org-hierarchy fixture database.
;; Used identically by q-interp under Q-conc (run-q-conc), real SQLite, and real
;; PostgreSQL.
(define seed-db
  (hash
   "accounts"
   (list
    '(1 10 0 0 "zero@t10.test")
    '(2 10 500 0 "alice@t10.test")
    '(3 10 250 1 "frozen@t10.test")
    '(4 10 1000 0 "bob@t10.test")
    '(5 20 750 0 "carol@t20.test")
    '(6 20 125 1 "dave@t20.test")
    '(7 30 0 0 "eve@t30.test"))
   "transfers"
   (list
    '(101 10 2 4 100)
    '(102 10 2 4 100)
    '(103 10 2 1 25)
    '(104 10 3 4 200)
    '(105 10 4 2 150)
    '(201 20 5 6 300)
    '(202 20 5 6 300))
   "org_edges"
   (list
    '(10 1 2)
    '(10 1 3)
    '(10 2 4)
    '(10 3 4)
    '(10 4 5)
    '(10 5 2)
    '(20 1 9)
    '(20 9 10))
   "org_members"
   (list
    '(10 100 1)
    '(10 101 4)
    '(20 100 1))
   "org_accounts"
   (list
    '(10 1 1)
    '(10 2 2)
    '(10 3 2)
    '(10 4 3)
    '(10 5 4)
    '(20 1 5)
    '(20 10 6))))

;; Ordered list of test cases: (list query-name (list (list param-name type val) ...))
(define test-cases
  (list
   (list "list_unfrozen_accounts" '(("tenant_id" "int" 10)))
   (list "list_unfrozen_accounts" '(("tenant_id" "int" 20)))
   (list "list_unfrozen_accounts" '(("tenant_id" "int" 999)))
   (list "tenant_balance_summary" '(("tenant_id" "int" 10)))
   (list "tenant_balance_summary" '(("tenant_id" "int" 20)))
   (list "tenant_balance_summary" '(("tenant_id" "int" 30)))
   (list "tenant_balance_summary" '(("tenant_id" "int" 999)))
   (list "outgoing_transfers_for_active" '(("tenant_id" "int" 10) ("min_amount" "int" 50)))
   (list "outgoing_transfers_for_active" '(("tenant_id" "int" 10) ("min_amount" "int" 1)))
   (list "outgoing_transfers_for_active" '(("tenant_id" "int" 20) ("min_amount" "int" 100)))
   (list "account_activity_ids" '(("tenant_id" "int" 10)))
   (list "account_activity_ids" '(("tenant_id" "int" 20)))
   (list "can_view_account" '(("tenant_id" "int" 10) ("user_id" "int" 100)))
   (list "can_view_account" '(("tenant_id" "int" 10) ("user_id" "int" 101)))
   (list "can_view_account" '(("tenant_id" "int" 20) ("user_id" "int" 100)))
   (list "can_view_account" '(("tenant_id" "int" 10) ("user_id" "int" 999)))
   (list "public_balance_totals" '())))

(define (sql-escape-val v)
  (cond
    [(eq? v 'null) "NULL"]
    [(exact-integer? v) (~a v)]
    [(boolean? v) (if v "1" "0")]
    [(string? v) (format "'~a'" (string-replace v "'" "''"))]
    [else (error 'q-oracle "unsupported value: ~s" v)]))

;; G2-20: a corpus file (checks/qnull/corpus.json) replaces the built-in seed
;; and cases: {"seed": {table: [row, ...]}, "cases": [[query, [[p, type, v], ...]], ...]}.
;; JSON null is SQL NULL ('null), seeded as NULL and printed as \N, the marker
;; q_sqlite_runner.c and q_pg_runner.c print for an SQL NULL.
(define (load-corpus path)
  (define j (call-with-input-file path read-json))
  (set! seed-db (for/hash ([(k v) (in-hash (hash-ref j 'seed))]) (values (symbol->string k) v)))
  (set! test-cases (hash-ref j 'cases)))

(define (emit-seed-sql schema-path)
  (define schema (load-q-schema schema-path))
  (for ([tbl (q-schema-tables schema)])
    (define tname (q-table-name tbl))
    (define cols (string-join (map q-col-name (q-table-cols tbl)) ", "))
    (for ([row (hash-ref seed-db tname '())])
      (printf "INSERT INTO ~a (~a) VALUES (~a);\n"
              tname
              cols
              (string-join (map sql-escape-val row) ", ")))))

(define (case-label params)
  (if (null? params)
      "none"
      (string-join (for/list ([p params]) (format "~a=~a" (first p) (third p))) ",")))

(define (emit-plan)
  (for ([tc test-cases])
    (match-define (list qname params) tc)
    (define parts
      (append (list qname (case-label params) (~a (length params)))
              (for/list ([p params]) (format "~a:~a" (second p) (if (eq? (third p) 'null) "\\N" (third p))))))
    (displayln (string-join parts "\t"))))

(define (format-row tup)
  (string-join
   (for/list ([v tup])
     (cond [(boolean? v) (if v "1" "0")]
           [(eq? v 'null) "\\N"]
           [else (~a v)]))
   "|"))

(define (emit-expected schema-path queries-path #:ordered? [ordered-mode? #f])
  (define schema (load-q-schema schema-path))
  (define raw (call-with-input-file queries-path read-json))
  (define entries (hash-ref raw 'queries))
  (define ast-map
    (for/hash ([e entries])
      (define nm (hash-ref e 'name))
      (define ast (or (hash-ref e 'opt #f) (elaborate-query-entry e schema)))
      (values nm ast)))
  (for ([tc test-cases])
    (match-define (list qname params) tc)
    (define ast (hash-ref ast-map qname))
    (define pmap (for/hash ([p params]) (values (first p) (third p))))
    (define rows (run-q-conc ast seed-db schema pmap))
    ;; Sort rows while preserving duplicates -> exact canonical bag representation. G2-24′: with
    ;; --ordered every query must be ordered at its top and its rows keep q-interp's order (a list).
    (when (and ordered-mode? (not (memq (string->symbol (format "~a" (car ast))) '(order-by limit keyset))))
      (error 'q-oracle "--ordered: query ~a is not ordered at its top" qname))
    (define lines (if ordered-mode? (map format-row rows) (sort (map format-row rows) string<?)))
    (printf "CASE ~a ~a\n" qname (case-label params))
    (for ([ln lines]) (displayln ln))
    (displayln "END")))

(module+ main
  (match (vector->list (current-command-line-arguments))
    [(list "--seed-sql" schema-path) (emit-seed-sql schema-path)]
    [(list "--plan") (emit-plan)]
    [(list "--expected" schema-path queries-path) (emit-expected schema-path queries-path)]
    [(list "--corpus" corpus-path more ...)
     (load-corpus corpus-path)
     (match more
       [(list "--seed-sql" schema-path) (emit-seed-sql schema-path)]
       [(list "--plan") (emit-plan)]
       [(list "--expected" schema-path queries-path) (emit-expected schema-path queries-path)]
       [(list "--ordered" schema-path queries-path) (emit-expected schema-path queries-path #:ordered? #t)]
       [other (error 'q-oracle "usage: q-oracle.rkt --corpus <corpus.json> (--seed-sql <schema> | --plan | --expected <schema> <queries> | --ordered <schema> <queries>), got ~s" other)])]
    [other (error 'q-oracle "usage: q-oracle.rkt (--seed-sql <schema> | --plan | --expected <schema> <queries>), got ~s" other)]))
