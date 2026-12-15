#lang racket/base
;; G2S construct table: bidirectional coverage report (G2S-01; G2S-DESIGN §1.4, Rev1 C2).
;; tcb-report class: support. It is the named differential of the `checked` row for
;; lang/g2s-constructs.rktd, whose mutant checks/mutants/CV-1.patch it kills (test below).
;;
;;   racket compiler/lang/g2s-coverage.rkt [TABLE]     report; exit 1 when coverage is red
;;
;; Coverage is red when any of these holds:
;;   - the table is malformed or a row's citation is not one of the admitted classes
;;     (g2s-table.rkt table-problems);
;;   - a ratified item names a row that does not exist (source -> row: UNCOVERED);
;;   - a row is named by no ratified item (row -> source: ORPHAN), so deleting any row,
;;     or adding an untraced one, is red;
;;   - one of the required sets below, transcribed here independently of the table, is
;;     not fully present: the 31 G2S-DESIGN §1.4 forms, A1-A10, E1-E10, the L§6 port
;;     fields with A4's, every emit phase value (Recheck N7), DSL-KERNEL K0-K11, and the
;;     DECIDE.md constructs that bind the language.
(require racket/list racket/string racket/format "g2s-table.rkt")
(provide coverage-problems coverage-report)

(define sources '(L D A E G2S-1.4 K DECIDE))

;; ---- independent transcriptions (do not derive these from the table) ----
;; G2S-DESIGN §1.4, "Top-level:".
(define required-top-heads
  '(spec-module type wire-format codec-rule config database session table tenant-param legacy port
    envelope http-error sql-errors env-outcome lock-decl formatter qfn defn syntax query op machine
    invariant lemma legacy-hole deviation legacy-snapshot asis-equiv fixture scenario))
;; G2-LANGUAGE §6 field table, plus A4 (delivery, crash_points).
(define required-port-fields
  '(op kind sync phase legacy-phase failure requires-sweeper idempotency dry-run scope-key memo
    staleness model verify domain delivery crash-points))
;; G2-LANGUAGE §6 phase values, plus the declared legacy in-tx emit position.
(define required-phases '(pre-tx in-tx post-commit post-handler in-handler worker legacy-in-tx))
;; DECIDE.md rulings binding the language: row id and required status.
(define required-decide
  '((stmt:swallow erratum) (swallow:as erratum) (swallow:catches erratum) (catch:sql erratum)
    (catch:throwable erratum) (swallow:default erratum) (swallow:holes proposed)
    (post-state:tx-lost erratum) (post-state:continue erratum) (env:no-active-transaction erratum)
    (stmt:collect-errors proposed) (collect-errors:check proposed) (collect-errors:then proposed)
    (deviation:requires erratum) (pipeline:order erratum)))
;; DSL-KERNEL K1-K11: the row ids for every form the K tables and K-section headings name.
(define required-kernel-rows
  '((K1 top:spec-module module:language module:imports module:base module:deviations)
    (K2 type:int type:newtype type:bool type:enum type:enum-open type:vocab type:decimal type:float type:text
        type:date type:datetime type:timestamp type:instant type:json type:record type:option type:patch
        type:variant type:array type:map type:cursor type:persist)
    (K3 top:wire-format top:codec-rule codec:default codec:php-json-decode input:decode respond:serialize)
    (K4 top:config top:database top:session session:status session:prepares session:server
        session:max-execution-time session:charset session:collation session:sql-mode session:time-zone
        session:isolation top:table table:refine top:tenant-param tenant-param:probe top:legacy legacy:refuse
        legacy:quarantine legacy:map legacy:report legacy:informational)
    (K5 top:defn defn:where expr:k.fits? top:syntax top:formatter top:qfn)
    (K6 top:port port:kind port:sync port:op port:phase port:legacy-phase port:failure port:requires-sweeper
        port:idempotency port:dry-run port:scope-key port:domain port:model port:verify port:delivery
        port:crash-points port:memo top:envelope top:http-error envelope:busy-body top:sql-errors
        sql-class:bad-param top:env-outcome env-outcome:post-state env-outcome:map env-outcome:reachable-if
        top:lock-decl lock-decl:template lock-decl:timeout-s lock-decl:scope lock-decl:lifetime
        lock-decl:reentrant lock-decl:participants lock-decl:sqlite)
    (K7 expr:i64 expr:dec expr:enum expr:lits expr:none expr:some expr:option-boundary expr:add expr:sub
        expr:le expr:lt expr:ge expr:gt expr:eq expr:ne expr:min2 expr:max2 expr:div pred:= pred:<> pred:<
        pred:<= pred:> pred:>= pred:and pred:or pred:not pred:is-null pred:not-null pred:null-safe-eq pred:in
        pred:contains expr:collate expr:coalesce expr:get-or expr:json-extract json-extract:bad-json expr:call
        pred:some-is pred:true? pred:false? pred:unknown? expr:trim expr:blank? expr:today-of)
    (K8 top:query query:lemma query:cardinality rel:from rel:join rel:left-join rel:where rel:select
        rel:distinct rel:exists rel:not-exists rel:group agg:count agg:count-col agg:min agg:max agg:sum
        rel:order rel:keyset keyset:cursor keyset:limit keyset:probe rel:offset rel:pick rel:group-concat
        dml:insert dml:update-present dml:update-dirty dml:soft-delete dml:delete dml:affected)
    (K9 top:op op:route route:constraint op:pipeline op:input op:body pipeline:authenticate
        pipeline:permission pipeline:dry-run dry-run:outer-tx pipeline:rate-limit pipeline:scope pipeline:audit
        stmt:let stmt:let-port stmt:read-one stmt:read-page clause:or stmt:decode-vocab stmt:when stmt:unless
        stmt:if stmt:case stmt:tx tx:on-env stmt:savepoint stmt:release stmt:rollback-to stmt:lock dml:on
        stmt:fail stmt:abort stmt:emit emit:phase phase:post-commit phase:legacy-in-tx stmt:collect-errors
        collect-errors:check collect-errors:then stmt:respond respond:headers top:legacy-snapshot)
    (K10 top:machine machine:state machine:selector machine:input machine:transition transition:guard
         transition:update transition:effects expr:get expr:put expr:sum)
    (K11 top:invariant invariant:about invariant:shape invariant:relies invariant:assume invariant:claim
         invariant:expect about:op about:ops about:machine about:query about:deviation shape:step
         shape:inductive shape:query shape:trace expect:pass expect:counterexample expect:witness
         claim:implies claim:forall-row claim:exists-row claim:unique claim:responds claim:responds-error
         claim:reaches claim:rows claim:autoinc claim:tenant-param claim:flags-off top:lemma lemma:twin
         lemma:uses top:asis-equiv asis-equiv:php asis-equiv:spec asis-equiv:corpus top:legacy-hole
         legacy-hole:ticket legacy-hole:summary top:deviation deviation:of deviation:status deviation:owner
         deviation:replace deviation:why top:fixture top:scenario)))
(define required-amendments '("A1" "A2" "A3" "A4" "A5" "A6" "A7" "A8" "A9" "A10"))
(define required-errata '("E1" "E2" "E3" "E4" "E5" "E6" "E7" "E8" "E9" "E10"))
(define required-ksecs '("K0" "K1" "K2" "K3" "K4" "K5" "K6" "K7" "K8" "K9" "K10" "K11"))

(define (item-src i) (cadr i))
(define (item-ref i) (caddr i))
(define (item-rows i) (cdddr i))

(define (coverage-problems t)
  (define out (reverse (table-problems t)))
  (define (bad fmt . args) (set! out (cons (apply format fmt args) out)))
  (define items (table-items t))
  (define ids (for/hash ([r (table-rows t)]) (values (row-id r) r)))
  (for ([i items])
    (unless (and (list? i) (>= (length i) 4) (eq? (car i) 'item) (memq (item-src i) sources)
                 (string? (item-ref i)) (andmap symbol? (item-rows i)))
      (bad "malformed ratified item ~s" i)))
  (define good-items (filter (lambda (i) (and (list? i) (>= (length i) 4) (memq (item-src i) sources))) items))
  ;; source -> row
  (for* ([i good-items] [id (item-rows i)] #:unless (hash-ref ids id #f))
    (bad "UNCOVERED ratified item [~a ~a]: no row ~a" (item-src i) (item-ref i) id))
  ;; row -> source
  (define named (for*/hash ([i good-items] [id (item-rows i)]) (values id #t)))
  (for ([r (table-rows t)] #:unless (hash-ref named (row-id r) #f))
    (bad "ORPHAN row ~a: no ratified item names it" (row-id r)))
  ;; required sets
  (define (items-of src) (filter (lambda (i) (eq? (item-src i) src)) good-items))
  (define (covered-by src id)
    (and (hash-ref ids id #f) (for/or ([i (items-of src)]) (memq id (item-rows i)))))
  (for ([h required-top-heads])
    (define id (string->symbol (format "top:~a" h)))
    (unless (covered-by 'G2S-1.4 id) (bad "REQUIRED G2S-DESIGN §1.4 form ~a: no row ~a under a G2S-1.4 item" h id)))
  (define tops (for/list ([r (table-rows t)] #:when (eq? (row-ctx r) 'top)) (row-head r)))
  (for ([h tops] #:unless (memq h required-top-heads))
    (bad "top-level row ~a is not a G2S-DESIGN §1.4 form" h))
  (for ([f required-port-fields])
    (define id (string->symbol (format "port:~a" f)))
    (unless (and (hash-ref ids id #f) (or (covered-by 'L id) (covered-by 'A id)))
      (bad "REQUIRED port field ~a (L§6/A4): no row ~a under an L or A item" f id)))
  (for ([p required-phases])
    (define id (string->symbol (format "phase:~a" p)))
    (unless (covered-by 'L id) (bad "REQUIRED emit phase ~a (L§6; Recheck N7): no row ~a under an L item" p id)))
  (for ([d required-decide])
    (define r (hash-ref ids (car d) #f))
    (cond [(not (covered-by 'DECIDE (car d))) (bad "REQUIRED DECIDE construct ~a: no row under a DECIDE item" (car d))]
          [(not (eq? (row-status r) (cadr d)))
           (bad "REQUIRED DECIDE construct ~a: status ~a, want ~a" (car d) (row-status r) (cadr d))]))
  (define (has-item-prefix src p)
    (for/or ([i (items-of src)])
      (and (regexp-match? (pregexp (string-append "^" (regexp-quote p) " ")) (item-ref i))
           (andmap (lambda (id) (hash-ref ids id #f)) (item-rows i)))))
  (for ([a required-amendments] #:unless (has-item-prefix 'A a)) (bad "REQUIRED amendment ~a: no item" a))
  (for ([e required-errata] #:unless (has-item-prefix 'E e)) (bad "REQUIRED erratum ~a: no item" e))
  (for ([k required-ksecs] #:unless (has-item-prefix 'K k)) (bad "REQUIRED DSL-KERNEL section ~a: no item" k))
  (for* ([sec required-kernel-rows] [id (cdr sec)])
    (unless (covered-by 'K id) (bad "REQUIRED DSL-KERNEL ~a row ~a: no row under a K item" (car sec) id)))
  (reverse out))

;; A deterministic report: counts, then problems, then the verdict line.
(define (coverage-report t)
  (define probs (coverage-problems t))
  (define rows (table-rows t))
  (define (count-by f keys) (for/list ([k keys]) (cons k (count (lambda (r) (equal? (f r) k)) rows))))
  (define lines
    (append
     (list (format "g2s construct table coverage (language ~a)" (table-language t))
           (format "rows ~a; ratified items ~a; operators ~a" (length rows) (length (table-items t))
                   (length (table-operators t))))
     (for/list ([p (count-by row-status '(ratified later deferred erratum r-g2s proposed))])
       (format "  status ~a: ~a" (car p) (cdr p)))
     (for/list ([p (count-by row-ksec required-ksecs)])
       (format "  section ~a: ~a rows" (car p) (cdr p)))
     (for/list ([s sources])
       (format "  items from ~a: ~a" s (count (lambda (i) (and (pair? (cdr i)) (eq? (cadr i) s))) (table-items t))))
     (list (format "  proposed heads (draft modules only): ~a"
                   (string-join (map symbol->string (proposed-heads t)) " ")))
     probs
     (list (if (null? probs)
               "PASS g2s-coverage: bidirectional; every citation admitted"
               (format "FAIL g2s-coverage: ~a problem(s)" (length probs))))))
  (values (string-join lines "\n" #:after-last "\n") (null? probs)))

(module+ main
  (define args (current-command-line-arguments))
  (define t (if (> (vector-length args) 0) (read-table (vector-ref args 0)) (read-table)))
  (define-values (text ok?) (coverage-report t))
  (void (write-string text))
  (unless ok? (exit 1)))

(module+ test
  (require rackunit racket/file racket/system racket/port racket/runtime-path)
  (define-runtime-path cv1-patch "../../checks/mutants/CV-1.patch")
  (define t (read-table))
  (define (red? t pat) (ormap (lambda (m) (regexp-match? pat m)) (coverage-problems t)))
  (define (without-row t id) (struct-copy table t [rows (filter (lambda (r) (not (eq? (row-id r) id))) (table-rows t))]))

  (check-equal? (coverage-problems t) '() "the shipped table covers bidirectionally")
  (define-values (rep1 ok1) (coverage-report t))
  (define-values (rep2 ok2) (coverage-report (read-table)))
  (check-true ok1)
  (check-equal? rep1 rep2 "the report is byte-stable over two runs")
  (check-regexp-match #rx"PASS g2s-coverage" rep1)

  ;; Delete one row -> red, for every row, naming the deleted row.
  (for ([r (table-rows t)])
    (define probs (coverage-problems (without-row t (row-id r))))
    (check-true (ormap (lambda (m) (regexp-match? (regexp-quote (format "no row ~a" (row-id r))) m)) probs)
                (format "deleting ~a is red" (row-id r))))
  ;; CV-1 (in memory): the ratified side notices a missing legacy-phase row.
  (check-true (red? (without-row t 'port:legacy-phase) #rx"UNCOVERED ratified item \\[L §6 field legacy_phase\\]"))
  (check-true (red? (without-row t 'port:legacy-phase) #rx"REQUIRED port field legacy-phase"))
  ;; An untraced row is red (row -> source).
  (check-true (red? (struct-copy table t [rows (cons (row 'expr:zz 'zz 'expr "K7" "L§8.1" 'ratified #f '() #f)
                                                      (table-rows t))])
                    #rx"ORPHAN row expr:zz"))
  ;; A row whose citation is none of the admitted classes is red.
  (check-true (red? (struct-copy table t [rows (map (lambda (r) (if (eq? (row-id r) 'port:domain)
                                                                     (struct-copy row r [cite "Recheck m4"]) r))
                                                     (table-rows t))])
                    #rx"BAD CITATION row port:domain"))
  ;; Removing the items of a required set is red even if the rows stay.
  (define (without-items t pred) (struct-copy table t [items (filter (lambda (i) (not (pred i))) (table-items t))]))
  (check-true (red? (without-items t (lambda (i) (equal? (caddr i) "E6 tx post-state lost; continue autocommit; no-active-transaction")))
                    #rx"REQUIRED erratum E6"))
  (check-true (red? (without-items t (lambda (i) (equal? (caddr i) "§6 phase worker"))) #rx"REQUIRED emit phase worker"))
  (check-true (red? (without-items t (lambda (i) (and (eq? (cadr i) 'G2S-1.4) (equal? (caddr i) "legacy-snapshot"))))
                    #rx"REQUIRED G2S-DESIGN §1.4 form legacy-snapshot"))
  (check-true (red? (without-items t (lambda (i) (eq? (cadr i) 'DECIDE))) #rx"REQUIRED DECIDE construct stmt:swallow"))
  ;; A DECIDE construct admitted at the wrong status is red: holes stays PROPOSED.
  (check-true (red? (struct-copy table t [rows (map (lambda (r) (if (eq? (row-id r) 'swallow:holes)
                                                                     (struct-copy row r [cite "A6"] [status 'erratum] [erratum 'E5]) r))
                                                     (table-rows t))])
                    #rx"swallow:holes: status erratum, want proposed"))
  ;; Required counts (independent transcriptions).
  (check-equal? (length required-top-heads) 31)
  (check-equal? (length required-port-fields) 17)
  (check-equal? (length required-phases) 7)
  (check-equal? (map car required-kernel-rows) '(K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11))
  (check-true (red? (without-items t (lambda (i) (equal? (caddr i) "K11 lemma"))) #rx"REQUIRED DSL-KERNEL K11 row top:lemma"))

  ;; CV-1 as a source mutant: apply checks/mutants/CV-1.patch to a scratch copy of the table.
  (define patch-exe (find-executable-path "patch"))
  (check-true (path? patch-exe) "patch(1) is on PATH")
  (when patch-exe
    (define dir (make-temporary-file "g2s-cv1-~a" 'directory))
    (dynamic-wind
     void
     (lambda ()
       (make-directory* (build-path dir "lang"))
       (copy-file default-table-path (build-path dir "lang" "g2s-constructs.rktd"))
       (define ok (parameterize ([current-output-port (open-output-nowhere)])
                    (system* patch-exe "-p1" "-F0" "-s" "-N" "-d" (path->string dir) "-i" (path->string cv1-patch))))
       (check-true ok "CV-1.patch applies to the shipped table")
       (define mt (read-table (build-path dir "lang" "g2s-constructs.rktd")))
       (check-false (row-by-id mt 'port:legacy-phase) "the mutant deletes the legacy-phase row")
       (define-values (mrep mok) (coverage-report mt))
       (check-false mok "CV-1: coverage is red")
       (check-regexp-match #rx"UNCOVERED ratified item \\[L §6 field legacy_phase\\]: no row port:legacy-phase" mrep))
     (lambda () (delete-directory/files dir)))))
