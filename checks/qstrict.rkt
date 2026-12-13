#lang racket/base
;; qstrict (G2-23′; G2-DAG-PG row G2-23′): untrusted harness of the strict corpus checks/qstrict in
;; checks/check-postgres.sh. It only wires the trusted and checked modules together and compares.
;;
;;   racket checks/qstrict.rkt render SCHEMA CORPUS OUT-DIR
;;     SCHEMA is q-import JSON (columns), CORPUS checks/qstrict/corpus.json (keys, seed, cases).
;;     Every statement must pass q-rules' check-dml-policy (no-div-in-dml, unsigned-arith-proved).
;;     Writes into OUT-DIR:
;;       schema.sql    q-render render-pg-typed-ddl (with the __range/__bmp/__date CHECKs) and
;;                     render-pg-keys (named PRIMARY KEY, UNIQUE, FOREIGN KEY)
;;       script.tsv    the q_pg_runner --tx script: per case, reset + seed (render-pg-dml, each must
;;                     succeed), BEGIN, the case's transaction (render-pg-tx: savepoints around the
;;                     `continue` statements), COMMIT, and a dump of every table
;;       expected.txt  q-interp q-tx under Q-conc in the runner's format, with each error as its
;;                     class set S ("STMT i err c1,c2"), and "PROBE 25P02" after a statement that
;;                     fails the op (the transaction is aborted: the next statement gets 25P02)
;;       env.sql       one DO block per (class, SQLSTATE) entry of compiler/sql-classes.rktd: RAISE
;;                     that SQLSTATE and catch it by the PostgreSQL condition name listed HERE
;;                     (independently of the table), so a wrong SQLSTATE in any row, env rows
;;                     included, is an uncaught error
;;       coverage.txt  one "MISMATCH coverage" line per case whose `class` is in no statement's S
;;                     (each row is about its class); empty when every case is (the check fails on
;;                     a non-empty file)
;;     Exit 2 when a class of kind stmt has no case whose `class` it is (one row per class).
;;
;;   racket checks/qstrict.rkt compare EXPECTED GOT
;;     Line by line: a runner line "STMT i err SQLSTATE CONSTRAINT" equals an expected
;;     "STMT i err S" when q-render's pg-error-class of (SQLSTATE, CONSTRAINT) is in S (PG's class
;;     in classes(S)); every other line must be equal (outcome, probe, post-state rows). Prints one
;;     MISMATCH line per difference; exit 0 when all cases are equal, 1 otherwise.
(require racket/list racket/string racket/port racket/file racket/match json
         "../compiler/q-import.rkt"
         (only-in "../compiler/q-interp.rkt" dcol dtable dtable-name dtable-cols dcol-type q-dml q-tx)
         (only-in "../compiler/q-dom.rkt" Q-conc)
         (only-in "../compiler/q-rules.rkt" check-dml-policy)
         (only-in "../compiler/q-render.rkt" render-pg-typed-ddl render-pg-keys render-pg-dml render-pg-tx
                  sql-class-table pg-error-class))

(define (fail fmt . a) (eprintf "qstrict: ~a\n" (apply format fmt a)) (exit 2))

;; PostgreSQL condition names (Appendix A of the PG manual), per class, one per table entry in order.
(define pg-conditions
  '((too-long string_data_right_truncation)
    (not-null not_null_violation)
    (out-of-range numeric_value_out_of_range check_violation)
    (bad-date invalid_datetime_format datetime_field_overflow check_violation)
    (dup-key unique_violation)
    (fk-missing foreign_key_violation)
    (bad-string check_violation)
    (bad-param invalid_text_representation)
    (deadlock deadlock_detected)
    (lock-wait-timeout lock_not_available)
    (statement-timeout query_canceled)))

(define (hex bs) (string-append* (for/list ([b bs]) (string-append (if (< b 16) "0" "") (number->string b 16)))))

(define (cell-text col v)
  (cond
    [(eq? v 'null) "\\N"]
    [else
     (match (dcol-type col)
       [(list 'decimal _ s _)
        (define k (expt 10 s))
        (define n (abs (* v k)))
        (unless (integer? n) (fail "decimal ~a has more than ~a places" v s))
        (define ip (quotient n k))
        (define fp (remainder n k))
        (string-append (if (and (negative? v) (not (zero? n))) "-" "") (number->string ip)
                       (if (zero? s) "" (string-append "." (let ([d (number->string fp)])
                                                            (string-append (make-string (- s (string-length d)) #\0) d)))))]
       [(list 'timestamp _) (string-append v "+00")]
       [_ (if (number? v) (number->string v) v)])]))

(define (dump-lines schema db)
  (append*
   (for/list ([tb schema])
     (cons (format "TABLE ~a" (dtable-name tb))
           (sort (for/list ([r (hash-ref db (dtable-name tb) '())])
                   (string-join (for/list ([c (dtable-cols tb)] [v r]) (cell-text c v)) "|"))
                 string<?)))))

(define (render schema-path corpus-path out)
  (define bs (call-with-input-file schema-path port->bytes))
  (define tables (import-schema-bytes bs (hex (sha256-bytes bs)) "tenant" #f))
  (define sj (with-input-from-bytes bs read-json))
  (define (raw-type t c)
    (hash-ref (findf (lambda (x) (equal? (hash-ref x 'name) c))
                     (hash-ref (hash-ref (hash-ref sj 'tables) (string->symbol t)) 'columns))
              'type))
  (define cj (call-with-input-file corpus-path read-json))
  (define keys (hash-ref cj 'keys))
  (define schema
    (for/list ([tb tables])
      (define t (imp-table-name tb))
      (define k (hash-ref keys (string->symbol t) (lambda () (fail "no keys for table ~a" t))))
      (dtable t
              (for/list ([c (imp-table-cols tb)])
                (dcol (imp-col-name c)
                      (if (regexp-match? #px"^\\s*tinyint\\(1\\)" (string-downcase (raw-type t (imp-col-name c))))
                          '(bool)
                          (imp-col-type c))
                      (imp-col-nullable? c) (imp-col-charset c)))
              (hash-ref k 'primary)
              (for/list ([u (hash-ref k 'unique)]) (cons (car u) (cadr u)))
              (hash-ref k 'fks))))
  (define (rules! stmt)
    (with-handlers ([(lambda (e) #t) (lambda (e) (fail "statement ~s rejected: ~a" stmt (if (exn? e) (exn-message e) e)))])
      (check-dml-policy stmt schema)))
  (define seed (hash-ref cj 'seed))
  (for-each rules! seed)
  (define seed-db
    (for/fold ([db (hash)]) ([s seed])
      (define-values (r db2) (q-dml Q-conc schema db s))
      (unless (eq? r 'ok) (fail "seed statement ~s gives ~s" s r))
      db2))
  (define all-tables (string-join (for/list ([tb schema]) (format "\"~a\"" (dtable-name tb))) ", "))
  (define seed-lines
    (for/list ([s seed])
      (define-values (sql ps) (render-pg-dml schema s))
      (string-join (append (list "SEED" sql (number->string (length ps)))
                           (for/list ([p ps]) (if (eq? p 'null) "\\N" p)))
                   "\t")))
  (define covered (make-hasheq))
  (define coverage '())
  (define-values (expected script)
    (for/lists (e s) ([c (hash-ref cj 'cases)])
      (define name (hash-ref c 'name))
      (define cls (let ([x (hash-ref c 'class)]) (and (string? x) (string->symbol x))))
      (define prog (for/list ([st (hash-ref c 'tx)]) (rules! (cadr st)) st))
      (define-values (trace outcome post) (q-tx Q-conc schema seed-db prog))
      (define all-s (append* (for/list ([t trace] #:when (pair? t)) (cdr t))))
      (when cls
        (unless (memq cls all-s)
          (set! coverage (cons (format "MISMATCH coverage: case ~a declares class ~a, in no statement's S ~s" name cls trace)
                               coverage)))
        (hash-set! covered cls #t))
      (values
       (append
        (list (format "CASE ~a" name))
        (for/list ([t trace] [i (in-naturals 1)])
          (if (eq? t 'ok)
              (format "STMT ~a ok" i)
              (format "STMT ~a err ~a" i (string-join (map symbol->string (cdr t)) ","))))
        (match outcome
          ['commit (list "OUTCOME commit")]
          [(list 'rollback i) (list "PROBE 25P02" (format "OUTCOME rollback ~a" i))])
        (dump-lines schema post)
        (list "END"))
       (append
        (list (format "CASE\t~a" name) (format "EXEC\tTRUNCATE ~a" all-tables))
        seed-lines
        (list "BEGIN")
        (render-pg-tx schema prog)
        (list "COMMIT")
        (for/list ([tb schema]) (format "DUMP\t~a\tSELECT * FROM \"~a\"" (dtable-name tb) (dtable-name tb)))
        (list "END")))))
  (for ([r sql-class-table] #:when (eq? (cadr r) 'stmt))
    (unless (hash-ref covered (car r) #f) (fail "class ~a has no corpus row" (car r))))
  (make-directory* out)
  (define (write-lines f ls) (call-with-output-file (build-path out f) #:exists 'truncate
                               (lambda (o) (for ([l ls]) (write-string l o) (newline o)))))
  (call-with-output-file (build-path out "schema.sql") #:exists 'truncate
    (lambda (o) (write-string (render-pg-typed-ddl tables raw-type) o) (write-string (render-pg-keys schema) o)))
  (write-lines "script.tsv" (append* script))
  (write-lines "expected.txt" (append* expected))
  (write-lines "coverage.txt" (reverse coverage))
  (write-lines "env.sql"
               (for*/list ([r sql-class-table]
                           [pc (in-list
                                (let ([conds (cdr (or (assq (car r) pg-conditions) (fail "no condition names for ~a" (car r))))])
                                  (unless (= (length conds) (length (cadddr r)))
                                    (fail "class ~a: ~a SQLSTATE entries, ~a condition names" (car r) (length (cadddr r)) (length conds)))
                                  (map cons (cadddr r) conds)))])
                 (format "DO $$ BEGIN RAISE SQLSTATE '~a'; EXCEPTION WHEN ~a THEN NULL; END $$; -- ~a"
                         (car (car pc)) (cdr pc) (car r))))
  (printf "qstrict: ~a cases, ~a tables, every stmt class covered\n" (length (hash-ref cj 'cases)) (length schema)))

(define (blocks lines)                      ; "CASE name" ... "END" -> ((name line ...) ...)
  (let loop ([ls lines] [cur #f] [acc '()])
    (cond [(null? ls) (reverse (if cur (cons (reverse cur) acc) acc))]
          [(regexp-match #rx"^CASE (.*)$" (car ls))
           => (lambda (m) (loop (cdr ls) (list (cadr m)) (if cur (cons (reverse cur) acc) acc)))]
          [cur (loop (cdr ls) (cons (car ls) cur) acc)]
          [else (loop (cdr ls) cur acc)])))

(define (compare exp-path got-path)
  (define ex (blocks (file->lines exp-path)))
  (define got (blocks (file->lines got-path)))
  (define bad 0)
  (define (mismatch name e g) (set! bad (add1 bad)) (printf "MISMATCH expected: [~a] ~a | got: ~a\n" name e g))
  (unless (equal? (map car ex) (map car got))
    (mismatch "cases" (map car ex) (map car got)))
  ;; per case, line by line, so a difference never shifts the next case
  (for ([eb ex])
    (define name (car eb))
    (define gb (or (assoc name got) (list name)))
    (define el (cdr eb))
    (define gl (cdr gb))
    (for ([i (in-range (max (length el) (length gl)))])
      (define e (and (< i (length el)) (list-ref el i)))
      (define g (and (< i (length gl)) (list-ref gl i)))
      (cond
        [(not (and e g)) (mismatch name (or e "<none>") (or g "<none>"))]
        [(regexp-match #px"^STMT ([0-9]+) err ([a-z,-]+)$" e)
         => (lambda (m)
              (match (regexp-match #px"^STMT ([0-9]+) err ([0-9A-Z]{5}) (\\S+)$" g)
                [(list _ gi st con)
                 (define cls (pg-error-class st (if (equal? con "-") #f con)))
                 (unless (and (equal? gi (cadr m)) cls
                              (member (symbol->string cls) (string-split (caddr m) ",")))
                   (mismatch name e (format "~a (class ~a)" g cls)))]
                [_ (mismatch name e g)]))]
        [(not (equal? e g)) (mismatch name e g)])))
  (cond [(zero? bad) (printf "qstrict: ~a cases equal (PG class in classes(S); outcome, probe and post-state equal)\n" (length ex))]
        [else (printf "qstrict: ~a mismatch(es)\n" bad) (exit 1)]))

(module+ main
  (match (current-command-line-arguments)
    [(vector "render" s c o) (render s c o)]
    [(vector "compare" e g) (compare e g)]
    [_ (fail "usage: qstrict.rkt render SCHEMA CORPUS OUT-DIR | compare EXPECTED GOT")]))
