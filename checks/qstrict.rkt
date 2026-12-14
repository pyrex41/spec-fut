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
;;   With "suite": "tx" (G2-39′; checks/qtx/corpus.json) the corpus is the transaction-semantics
;;   corpus instead: keys may declare per-table "defaults" (identity, db-clock, {"lit": s}); no class
;;   coverage and no env rows. After the seed the identity sequences are set (render-pg-setval, and
;;   q-identity-sync on the model). Every statement is rendered #:result?, and its expected
;;   "RESULT i affected last-id @clock<i>" comes from q-interp. A case holds either
;;     "txs"       transactions run one after another from the seed (the identity draw of a rolled
;;                 back one stands), statements numbered across them; the runner sleeps 1 ms before
;;                 each statement so that statement_timestamp() is distinct at microseconds; or
;;     "sessions"  steps on session A (the runner's main one) and B (a second connection):
;;                 [A begin|begin-rr|commit], [A isolation] (A's transaction_isolation: q-render's
;;                 pg-isolation, or "repeatable read" after begin-rr), [s ask SQL ROWS] (rows given
;;                 literally: an engine observation), [s on SQL], [B dml STMT] (autocommit, q-dml on
;;                 the committed state) and [A dump TABLE]. The dump's expected rows are this
;;                 harness's isolation model over the q-dml states: READ COMMITTED reads the state
;;                 committed when the statement starts, REPEATABLE READ the state at A's first
;;                 statement in the transaction (A itself never writes in a session case).
;;
;;   racket checks/qstrict.rkt lock-render SCHEMA CORPUS S0-LOCK-TIMEOUT OUT-DIR   (G2-40′)
;;     CORPUS checks/qlock/corpus.json: keys, seed, lock templates (name id lo hi wait-ms) and cases;
;;     a case has `elsewhere` (keys session B holds for the whole case), `tx` (q-tx-locks steps) and
;;     `probes` ([after-step, "held", name, param] by session B, [after-step, "lock_timeout"] in
;;     this session). Writes schema.sql (as render, plus render-lock-ddl), script.tsv (B takes the
;;     `elsewhere` keys; BEGIN; render-pg-op; COMMIT; AFTER pg-lock-release-all on both paths; then
;;     for every key the case took a "held" probe and the session's advisory-lock count; B releases)
;;     and expected.txt (q-interp q-tx-locks under Q-conc: LOCK i 0|1, TX i ok, STMT lines as
;;     render, HELD from the lock counts after that step, LOCK_TIMEOUT = S0-LOCK-TIMEOUT; after the
;;     outermost end every key is free and the count is 0: q-interp's outermost lifetime).
;;
;;   racket checks/qstrict.rkt compare EXPECTED GOT
;;     Line by line: a runner line "STMT i err SQLSTATE CONSTRAINT" equals an expected
;;     "STMT i err S" when q-render's pg-error-class of (SQLSTATE, CONSTRAINT) is in S (PG's class
;;     in classes(S)); every other line must be equal (outcome, probe, post-state rows). Prints one
;;     MISMATCH line per difference; exit 0 when all cases are equal, 1 otherwise. Before comparing,
;;     each got RESULT line's clock (statement_timestamp(), timestamptz text) becomes @clock<i>, as
;;     does every dump cell equal to it (with or without its "+00"); two statements with one clock
;;     value are a MISMATCH (db_clock is per statement).
(require racket/list racket/string racket/port racket/file racket/match json
         "../compiler/q-import.rkt"
         (only-in "../compiler/q-interp.rkt" dcol dtable dtable-name dtable-cols dcol-type q-dml q-tx q-tx-locks
                  q-identity-sync)
         (only-in "../compiler/q-dom.rkt" Q-conc)
         (only-in "../compiler/q-rules.rkt" check-dml-policy)
         (only-in "../compiler/q-render.rkt" render-pg-typed-ddl render-pg-keys render-pg-dml render-pg-tx
                  render-pg-setval pg-isolation sql-class-table pg-error-class pg-lock-key render-lock-ddl
                  render-pg-op pg-lock-release-all))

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
    [(and (pair? v) (eq? (car v) 'db-clock)) (format "@clock~a" (cadr v))]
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

(define (table-lines tb db)
  (cons (format "TABLE ~a" (dtable-name tb))
        (sort (for/list ([r (hash-ref db (dtable-name tb) '())])
                (string-join (for/list ([c (dtable-cols tb)] [v r]) (cell-text c v)) "|"))
              string<?)))
(define (dump-lines schema db) (append* (for/list ([tb schema]) (table-lines tb db))))

(define (json->sexp x)                      ; JSON defaults: "identity" | "db-clock" | {"lit": s}
  (match x
    ["identity" 'identity]
    ["db-clock" 'db-clock]
    [(hash-table ('lit (? string? v))) (list 'lit v)]
    [_ (fail "unknown default ~s" x)]))

(define (strict-schema schema-path keys)   ; -> (values imported-tables dtable-schema raw-type)
  (define bs (call-with-input-file schema-path port->bytes))
  (define tables (import-schema-bytes bs (hex (sha256-bytes bs)) "tenant" #f))
  ;; keys come from one source (q-render "Keys"): corpus.json through render-pg-keys, so the typed
  ;; DDL must render none
  (for ([tb tables] #:when (or (pair? (imp-table-primary tb)) (pair? (imp-table-unique tb))))
    (fail "table ~a: schema.json declares a primary or unique key; keys belong in corpus.json" (imp-table-name tb)))
  (define sj (with-input-from-bytes bs read-json))
  (define (raw-type t c)
    (hash-ref (findf (lambda (x) (equal? (hash-ref x 'name) c))
                     (hash-ref (hash-ref (hash-ref sj 'tables) (string->symbol t)) 'columns))
              'type))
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
              (hash-ref k 'fks)
              (sort (for/list ([(c d) (hash-ref k 'defaults (hash))]) (cons (symbol->string c) (json->sexp d)))
                    string<? #:key car))))
  (values tables schema raw-type))

(define (render schema-path corpus-path out)
  (define cj (call-with-input-file corpus-path read-json))
  (define-values (tables schema raw-type) (strict-schema schema-path (hash-ref cj 'keys)))
  (define (rules! stmt)
    (with-handlers ([(lambda (e) #t) (lambda (e) (fail "statement ~s rejected: ~a" stmt (if (exn? e) (exn-message e) e)))])
      (check-dml-policy stmt schema)))
  (define seed (hash-ref cj 'seed))
  (for-each rules! seed)
  (define seed-db
    (for/fold ([db (hash)]) ([s seed])
      (define-values (r db2) (q-dml Q-conc schema db s))
      (unless (eq? (car r) 'ok) (fail "seed statement ~s gives ~s" s r))
      db2))
  (define tx-suite? (equal? (hash-ref cj 'suite "strict") "tx"))
  (define seed-db* (q-identity-sync schema seed-db))
  (define all-tables (string-join (for/list ([tb schema]) (format "\"~a\"" (dtable-name tb))) ", "))
  (define seed-lines
    (for/list ([s seed])
      (define-values (sql ps _pre) (render-pg-dml schema s))
      (string-join (append (list "SEED" sql (number->string (length ps)))
                           (for/list ([p ps]) (if (eq? p 'null) "\\N" p)))
                   "\t")))
  (define setval-lines (for/list ([q (render-pg-setval schema)]) (string-append "EXEC\t" q)))
  (define (dump-script) (for/list ([tb schema]) (format "DUMP\t~a\tSELECT * FROM \"~a\"" (dtable-name tb) (dtable-name tb))))
  (define (tx-case c name)
    ;; transactions in order from the seed state; the model threads q-tx's database, counters included
    (for/fold ([db seed-db*] [first 1] [ex '()] [sc '()] #:result (values (append ex (dump-lines schema db)) sc))
              ([tx (hash-ref c 'txs)])
      (define prog (for/list ([st tx]) (rules! (cadr st)) st))
      (define-values (trace outcome post) (q-tx Q-conc schema db prog #:first first))
      (values post (+ first (length prog))
              (append ex
                      (append*
                       (for/list ([t trace] [i (in-naturals first)])
                         (if (eq? (car t) 'ok)
                             (list (format "STMT ~a ok" i)
                                   (format "RESULT ~a ~a ~a @clock~a" i (cadr t) (if (eq? (caddr t) 'null) "-" (caddr t)) i))
                             (list (format "STMT ~a err ~a" i (string-join (map symbol->string (cdr t)) ","))))))
                      (match outcome
                        ['commit (list "OUTCOME commit")]
                        [(list 'rollback i) (list "PROBE 25P02" (format "OUTCOME rollback ~a" i))]))
              (append sc (list "BEGIN")
                      (append* (for/list ([line (render-pg-tx schema prog #:first first #:result? #t)])
                                 (list "EXEC\tSELECT pg_sleep(0.001)" line)))
                      (list "COMMIT")))))
  (define (session-case c name)
    ;; committed: the committed state; snap: A's REPEATABLE READ snapshot (#f until A's first statement)
    (define committed seed-db*)
    (define rr? #f)
    (define snap #f)
    (define in-tx? #f)
    (define (a-reads!) (when (and in-tx? rr? (not snap)) (set! snap committed)))
    (define (view) (if (and in-tx? rr?) snap committed))
    (define ex '())
    (define sc '())
    (define (emit! e s) (set! ex (append ex e)) (set! sc (append sc s)))
    (for ([st (hash-ref c 'sessions)])
      (match st
        [(list "A" "begin") (set! in-tx? #t) (set! rr? #f) (set! snap #f) (emit! '() (list "ON\tA\tBEGIN"))]
        [(list "A" "begin-rr") (set! in-tx? #t) (set! rr? #t) (set! snap #f)
                               (emit! '() (list "ON\tA\tBEGIN ISOLATION LEVEL REPEATABLE READ"))]
        [(list "A" "commit") (set! in-tx? #f) (emit! '() (list "ON\tA\tCOMMIT"))]
        [(list "A" "isolation")
         (a-reads!)
         (emit! (list "ROWS A" (if rr? "repeatable read" pg-isolation))
                (list "ASK\tA\tSELECT current_setting('transaction_isolation')"))]
        [(list (and s (or "A" "B")) "ask" (? string? q) (list (? string? rows) ...))
         (when (equal? s "A") (a-reads!))
         (emit! (cons (format "ROWS ~a" s) (sort rows string<?)) (list (format "ASK\t~a\t~a" s q)))]
        [(list (and s (or "A" "B")) "on" (? string? q))
         (when (equal? s "A") (a-reads!))
         (emit! '() (list (format "ON\t~a\t~a" s q)))]
        [(list "B" "dml" stmt)
         (rules! stmt)
         (define-values (r db2) (q-dml Q-conc schema committed stmt))
         (unless (eq? (car r) 'ok) (fail "case ~a: B statement ~s gives ~s" name stmt r))
         (set! committed db2)
         (define-values (sql ps pre) (render-pg-dml schema stmt))
         (emit! '() (append (if pre (list (string-append "ON\tB\t" pre)) '())
                            (list (string-join (append (list "BDML" sql (number->string (length ps)))
                                                       (for/list ([p ps]) (if (eq? p 'null) "\\N" p)))
                                               "\t"))))]
        [(list "A" "dump" (? string? t))
         (a-reads!)
         (define tb (or (findf (lambda (x) (equal? (dtable-name x) t)) schema) (fail "case ~a: unknown table ~a" name t)))
         (emit! (table-lines tb (view)) (list (format "DUMP\t~a\tSELECT * FROM \"~a\"" t t)))]
        [_ (fail "case ~a: bad session step ~s" name st)]))
    (when in-tx? (fail "case ~a: A's transaction is left open" name))
    (values ex sc))
  (define covered (make-hasheq))
  (define coverage '())
  (define-values (expected script)
    (for/lists (e s) ([c (hash-ref cj 'cases)])
      (define name (hash-ref c 'name))
      (define-values (tx-ex tx-sc)
        (cond [(not tx-suite?) (values #f #f)]
              [(hash-has-key? c 'txs) (tx-case c name)]
              [(hash-has-key? c 'sessions) (session-case c name)]
              [else (fail "case ~a: neither txs nor sessions" name)]))
      (if tx-suite?
          (values (append (list (format "CASE ~a" name)) tx-ex (list "END"))
                  (append (list (format "CASE\t~a" name) (format "EXEC\tTRUNCATE ~a" all-tables))
                          seed-lines setval-lines tx-sc
                          (if (hash-has-key? c 'txs) (dump-script) '())
                          (list "END")))
      (let ()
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
          (if (eq? (car t) 'ok)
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
        (list "END")))))))
  (unless tx-suite?
    (for ([r sql-class-table] #:when (eq? (cadr r) 'stmt))
      (unless (hash-ref covered (car r) #f) (fail "class ~a has no corpus row" (car r)))))
  (make-directory* out)
  (define (write-lines f ls) (call-with-output-file (build-path out f) #:exists 'truncate
                               (lambda (o) (for ([l ls]) (write-string l o) (newline o)))))
  (call-with-output-file (build-path out "schema.sql") #:exists 'truncate
    (lambda (o) (write-string (render-pg-typed-ddl tables raw-type) o) (write-string (render-pg-keys schema) o)))
  (write-lines "script.tsv" (append* script))
  (write-lines "expected.txt" (append* expected))
  (write-lines "coverage.txt" (reverse coverage))
  (write-lines "env.sql"
               (for*/list ([r (if tx-suite? '() sql-class-table)]
                           [pc (in-list
                                (let ([conds (cdr (or (assq (car r) pg-conditions) (fail "no condition names for ~a" (car r))))])
                                  (unless (= (length conds) (length (cadddr r)))
                                    (fail "class ~a: ~a SQLSTATE entries, ~a condition names" (car r) (length (cadddr r)) (length conds)))
                                  (map cons (cadddr r) conds)))])
                 (format "DO $$ BEGIN RAISE SQLSTATE '~a'; EXCEPTION WHEN ~a THEN NULL; END $$; -- ~a"
                         (car (car pc)) (cdr pc) (car r))))
  (printf (if tx-suite? "qstrict: ~a cases, ~a tables (suite tx)\n" "qstrict: ~a cases, ~a tables, every stmt class covered\n")
          (length (hash-ref cj 'cases)) (length schema)))

(define (lock-render schema-path corpus-path s0-lt out)
  (define cj (call-with-input-file corpus-path read-json))
  (define-values (tables schema raw-type) (strict-schema schema-path (hash-ref cj 'keys)))
  (define tpls (hash-ref cj 'templates))
  (define (rules! stmt)
    (with-handlers ([(lambda (e) #t) (lambda (e) (fail "statement ~s rejected: ~a" stmt (if (exn? e) (exn-message e) e)))])
      (check-dml-policy stmt schema)))
  (define seed (hash-ref cj 'seed))
  (for-each rules! seed)
  (define seed-db
    (for/fold ([db (hash)]) ([s seed])
      (define-values (r db2) (q-dml Q-conc schema db s))
      (unless (eq? (car r) 'ok) (fail "seed statement ~s gives ~s" s r))
      db2))
  (define all-tables (string-join (for/list ([tb schema]) (format "\"~a\"" (dtable-name tb))) ", "))
  (define seed-lines
    (for/list ([s seed])
      (define-values (sql ps _pre) (render-pg-dml schema s))
      (string-join (append (list "SEED" sql (number->string (length ps)))
                           (for/list ([p ps]) (if (eq? p 'null) "\\N" p)))
                   "\t")))
  (define (key-of name p)
    (define t (or (assoc name tpls) (fail "no template ~a" name)))
    (pg-lock-key (cadr t) p))
  (define (held-sql k)
    (format "SELECT CASE WHEN pg_try_advisory_lock(~a) THEN 'free' || left(pg_advisory_unlock(~a)::text, 0) ELSE 'held' END" k k))
  (define advisory-sql "SELECT count(*) FROM pg_locks WHERE locktype = 'advisory' AND pid = pg_backend_pid()")
  (define-values (expected script)
    (for/lists (e s) ([c (hash-ref cj 'cases)])
      (define name (hash-ref c 'name))
      (define busy (hash-ref c 'elsewhere))
      (define prog (for/list ([st (hash-ref c 'tx)])
                     (when (member (car st) '("fail" "continue")) (rules! (cadr st)))
                     st))
      (define-values (trace outcome post held) (q-tx-locks Q-conc schema seed-db prog #:templates tpls #:elsewhere busy))
      (define ok-steps (if (eq? outcome 'commit) (length trace) (sub1 (cadr outcome))))
      (define probes (hash-ref c 'probes))
      (define (probes-after i)
        (for/list ([pr probes] #:when (equal? (car pr) i))
          (unless (<= 1 i ok-steps) (fail "case ~a: a probe after step ~a, not an executed ok step" name i))
          (match pr
            [(list _ "held" n p)
             (when (member (list n p) busy) (fail "case ~a: held probe on a key session B holds" name))
             (define id (cadr (or (assoc n tpls) (fail "no template ~a" n))))
             (list (format "QB\tHELD ~a ~a\t~a" n p (held-sql (key-of n p)))
                   (format "HELD ~a ~a ~a" n p
                           (if (positive? (hash-ref (list-ref held (sub1 i)) (cons id p) 0)) "held" "free")))]
            [(list _ "lock_timeout")
             (list (format "QA\tLOCK_TIMEOUT\tSELECT current_setting('lock_timeout')") (format "LOCK_TIMEOUT ~a" s0-lt))]
            [_ (fail "case ~a: bad probe ~s" name pr)])))
      (define taken                       ; (name param) of every key this session took
        (remove-duplicates
         (for/list ([st prog] [t trace] #:when (equal? t '(lock 1))) (list (cadr st) (caddr st)))))
      (define step-lines (render-pg-op schema tpls prog))
      (define (exp-step t i)
        (match (list-ref prog (sub1 i))
          [(list (or "savepoint" "release" "rollback-to")) (format "TX ~a ok" i)]
          [_ (match t
               [(cons 'ok _) (format "STMT ~a ok" i)]
               [(list 'lock v) (format "LOCK ~a ~a" i v)]
               [(cons 'err cs) (format "STMT ~a err ~a" i (string-join (map symbol->string cs) ","))])]))
      (define end-probes
        (append (for/list ([k taken])
                  (list (format "QB\tHELD ~a ~a\t~a" (car k) (cadr k) (held-sql (key-of (car k) (cadr k))))
                        (format "HELD ~a ~a free" (car k) (cadr k))))
                (list (list (format "QA\tADVISORY\t~a" advisory-sql) "ADVISORY 0"))))
      (values
       (append
        (list (format "CASE ~a" name))
        (append* (for/list ([t trace] [i (in-naturals 1)])
                   (cons (exp-step t i) (map cadr (probes-after i)))))
        (match outcome
          ['commit (list "OUTCOME commit")]
          [(list 'rollback i) (list "PROBE 25P02" (format "OUTCOME rollback ~a" i))])
        (map cadr end-probes)
        (dump-lines schema post)
        (list "END"))
       (append
        (list (format "CASE\t~a" name) (format "EXEC\tTRUNCATE ~a" all-tables))
        seed-lines
        (for/list ([b busy]) (format "B\tSELECT pg_advisory_lock(~a)" (key-of (car b) (cadr b))))
        (list "BEGIN")
        (append* (for/list ([l step-lines] [i (in-naturals 1)])
                   (cons l (if (<= i ok-steps) (map car (probes-after i)) '()))))
        (list "COMMIT" (format "AFTER\t~a" pg-lock-release-all))
        (map car end-probes)
        (list "B\tSELECT pg_advisory_unlock_all()")
        (for/list ([tb schema]) (format "DUMP\t~a\tSELECT * FROM \"~a\"" (dtable-name tb) (dtable-name tb)))
        (list "END")))))
  (make-directory* out)
  (define (write-lines f ls) (call-with-output-file (build-path out f) #:exists 'truncate
                               (lambda (o) (for ([l ls]) (write-string l o) (newline o)))))
  (call-with-output-file (build-path out "schema.sql") #:exists 'truncate
    (lambda (o) (write-string (render-pg-typed-ddl tables raw-type) o) (write-string (render-pg-keys schema) o)
                (write-string (render-lock-ddl 'pg) o)))
  (write-lines "script.tsv" (append* script))
  (write-lines "expected.txt" (append* expected))
  (printf "qlock: ~a cases, ~a lock templates\n" (length (hash-ref cj 'cases)) (length tpls)))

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
    ;; db_clock: each got RESULT's clock becomes @clock<i>, in the RESULT line and in dump cells
    (define clocks (make-hash))
    (for ([g (cdr gb)])
      (match (regexp-match #px"^RESULT ([0-9]+) \\S+ \\S+ (.+)$" g)
        [(list _ i c)
         (if (hash-ref clocks c #f)
             (mismatch name (format "a db_clock per statement (RESULT ~a)" i) (format "the clock of statement ~a again: ~a" (hash-ref clocks c) c))
             (hash-set! clocks c i))]
        [_ (void)]))
    (define (tok cell)
      (define i (or (hash-ref clocks cell #f) (hash-ref clocks (string-append cell "+00") #f)))
      (if i (format "@clock~a" i) cell))
    (define gl0
      (for/list ([g (cdr gb)])
        (match (regexp-match #px"^(RESULT [0-9]+ \\S+ \\S+) (.+)$" g)
          [(list _ head c) (format "~a ~a" head (tok c))]
          [_ (if (zero? (hash-count clocks)) g (string-join (map tok (string-split g "|" #:trim? #f)) "|"))])))
    ;; rows are sorted again after the substitution (the runner sorted the raw text)
    (define gl (let loop ([ls gl0] [acc '()])
                 (cond [(null? ls) (reverse acc)]
                       [(regexp-match? #px"^(TABLE|ROWS) " (car ls))
                        (define-values (rows rest)
                          (splitf-at (cdr ls) (lambda (l) (not (regexp-match? #px"^(CASE|STMT|RESULT|OUTCOME|PROBE|TABLE|ROWS|END)( |$)" l)))))
                        (loop rest (append (reverse (sort rows string<?)) (list (car ls)) acc))]
                       [else (loop (cdr ls) (cons (car ls) acc))])))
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
    [(vector "lock-render" s c lt o) (lock-render s c lt o)]
    [_ (fail "usage: qstrict.rkt render SCHEMA CORPUS OUT-DIR | lock-render SCHEMA CORPUS S0-LOCK-TIMEOUT OUT-DIR | compare EXPECTED GOT")]))
