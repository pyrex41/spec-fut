#lang racket/base
;; q-import differential (G2-19; G2-DESIGN §3.3: "the importer cross-checks every resolved column
;; against information_schema.COLUMNS in the sandbox"). tcb-report class: untrusted (harness).
;;
;;   racket checks/q-import-diff.rkt SCHEMA SHA256 DATABASE [TABLE ...]
;;
;; Needs a running sandbox MySQL (MYSQL_UNIX_PORT; nix/db-sandbox.sh) and `mysql` on PATH. It talks
;; only to that socket (--no-defaults --protocol=SOCKET, no option files read) and refuses to run
;; unless MYSQL_UNIX_PORT is set and the server reports @@skip_networking = 1 (the sandbox has no TCP).
;; Not compared: keys, FKs and defaults (q-import exports them unchecked; see its header).
;; 1. Renders the source DDL from the RAW schema JSON, independently of compiler/q-import.rkt: each
;;    column with its raw type, the charset/collation clauses exactly as the JSON states them (none
;;    when null), and NULL/NOT NULL; each table with the table-level DEFAULT CHARSET / COLLATE the
;;    JSON states. No defaults, keys or foreign keys: the compared facts are per column.
;; 2. Loads it into a fresh database created with the SERVER default (utf8mb4_0900_ai_ci, asserted
;;    by checks/check-db-sandbox.sh), so MySQL, not the harness, resolves every unstated collation.
;; 3. Compares information_schema.COLUMNS (COLUMN_TYPE, IS_NULLABLE, CHARACTER_SET_NAME,
;;    COLLATION_NAME) row by row against q-import's facts for the same tables.
;; Exit 0: every column equal (prints "q-import-diff: PASS N tables, M columns"). Exit 1: a mismatch
;; (prints each "MISMATCH" line). Exit 2: harness error.
(require racket/list racket/string racket/port racket/system json "../compiler/q-import.rkt")

(define args (vector->list (current-command-line-arguments)))
(unless (>= (length args) 3)
  (eprintf "usage: racket checks/q-import-diff.rkt SCHEMA SHA256 DATABASE [TABLE ...]\n") (exit 2))
(define-values (schema sha db tables)
  (values (car args) (cadr args) (caddr args) (if (null? (cdddr args)) #f (cdddr args))))

(define imported
  (with-handlers ([exn:fail? (lambda (e) (eprintf "q-import-diff: import refused: ~a\n" (exn-message e)) (exit 2))])
    (import-schema schema sha db tables)))
(define names (map imp-table-name imported))

;; ---- 1. the source DDL, from the raw JSON
(define raw (hash-ref (call-with-input-file schema read-json) 'tables))
(define (q id) (string-append "`" id "`"))
(define (opt v fmt) (if (string? v) (format fmt v) ""))
(define (table-ddl n)
  (define t (hash-ref raw (string->symbol n)))
  (format "CREATE TABLE ~a (\n~a\n) ENGINE=InnoDB~a~a;\n" (q n)
          (string-join
           (for/list ([c (hash-ref t 'columns)])
             (format "  ~a ~a~a~a ~a" (q (hash-ref c 'name)) (hash-ref c 'type)
                     (opt (hash-ref c 'charset #f) " CHARACTER SET ~a") (opt (hash-ref c 'collation #f) " COLLATE ~a")
                     (if (hash-ref c 'nullable) "NULL" "NOT NULL")))
           ",\n")
          (opt (hash-ref t 'charset #f) " DEFAULT CHARSET=~a")
          (opt (hash-ref t 'collation #f) " COLLATE=~a")))

(define dbname "q_import_diff")
(define ddl (string-append* (format "DROP DATABASE IF EXISTS ~a;\nCREATE DATABASE ~a;\nUSE ~a;\n" dbname dbname dbname)
                            (map table-ddl names)))

;; ---- 2. load, 3. read information_schema
(define mysql (or (find-executable-path "mysql") (begin (eprintf "q-import-diff: no mysql on PATH\n") (exit 2))))
(define sock (let ([s (getenv "MYSQL_UNIX_PORT")])
               (if (and s (not (string=? s ""))) s
                   (begin (eprintf "q-import-diff: MYSQL_UNIX_PORT is not set; refusing to run DDL outside the sandbox\n") (exit 2)))))
(define (mysql! input . as)
  (define out (open-output-string)) (define err (open-output-string))
  (define ok
    (parameterize ([current-input-port (open-input-string input)] [current-output-port out] [current-error-port err])
      (apply system* mysql "--no-defaults" "--protocol=SOCKET" (string-append "--socket=" sock) "-uroot" as)))
  (unless ok (eprintf "q-import-diff: mysql failed: ~a\n" (get-output-string err)) (exit 2))
  (get-output-string out))
(unless (equal? (string-trim (mysql! "SELECT @@skip_networking;\n" "-N" "-B")) "1")
  (eprintf "q-import-diff: the server on ~a has networking enabled; not the sandbox\n" sock) (exit 2))

(void (mysql! ddl "-N" "-B"))
(define is-rows
  (mysql! (format "SELECT TABLE_NAME, COLUMN_NAME, COLUMN_TYPE, IS_NULLABLE, IFNULL(CHARACTER_SET_NAME,'NULL'), IFNULL(COLLATION_NAME,'NULL') FROM information_schema.COLUMNS WHERE TABLE_SCHEMA='~a' ORDER BY TABLE_NAME, ORDINAL_POSITION;\n" dbname)
          "-N" "-B"))
(void (mysql! (format "DROP DATABASE ~a;\n" dbname) "-N" "-B"))
(define server (for/hash ([l (string-split is-rows "\n")] #:unless (string=? l ""))
                 (define f (string-split l "\t" #:trim? #f))
                 (values (cons (car f) (cadr f)) (cddr f))))

(define mismatches
  (for*/list ([t imported] [c (imp-table-cols t)]
              #:unless (equal? (hash-ref server (cons (imp-table-name t) (imp-col-name c)) #f)
                               (list (column-type-string (imp-col-type c)
                                                         (hash-ref (findf (lambda (r) (equal? (hash-ref r 'name) (imp-col-name c)))
                                                                          (hash-ref (hash-ref raw (string->symbol (imp-table-name t))) 'columns))
                                                                   'type))
                                     (if (imp-col-nullable? c) "YES" "NO")
                                     (or (imp-col-charset c) "NULL") (or (imp-col-collation c) "NULL"))))
    (format "MISMATCH ~a.~a: information_schema ~s, q-import (~a ~a ~a ~a)" (imp-table-name t) (imp-col-name c)
            (hash-ref server (cons (imp-table-name t) (imp-col-name c)) #f)
            (column-type-string (imp-col-type c) "") (if (imp-col-nullable? c) "YES" "NO")
            (or (imp-col-charset c) "NULL") (or (imp-col-collation c) "NULL"))))
(define ncols (for/sum ([t imported]) (length (imp-table-cols t))))
(unless (= ncols (hash-count server))
  (eprintf "q-import-diff: information_schema has ~a columns, q-import ~a\n" (hash-count server) ncols) (exit 1))
(for ([m mismatches]) (displayln m))
(cond
  [(null? mismatches) (printf "q-import-diff: PASS ~a tables, ~a columns (schema sha256 ~a, database ~a)\n" (length names) ncols sha db)]
  [else (printf "q-import-diff: FAIL ~a of ~a columns differ\n" (length mismatches) ncols) (exit 1)])
