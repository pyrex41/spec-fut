#lang racket/base
;; legacy (G2-28′; G2-DAG-PG row G2-28′, G2-DESIGN §4, Critic C14, C16, C17): the legacy-row
;; contract, DB-neutral. Each LR entry of a contract (checks/legacy/contract.json is the fixture's)
;; compiles to
;;   (i)  a row checker over source dumps in the `SELECT … INTO OUTFILE` TSV shape (one file
;;        <table>.tsv per table, columns in schema order, tab-separated, `\N` = NULL, backslash
;;        escapes), whose per-row verdict goes through codec-ref's decode policies
;;        (apply-decode-policy: refuse | quarantine | map | report), and
;;   (ii) a PostgreSQL constraint where the predicate is row-local and the PG column type does not
;;        already exclude the violation: a CHECK named <col>__<suffix> (23514), or, for LR-07, a
;;        FOREIGN KEY named <col>__lr07 (23503) onto its target's primary key, which the typed DDL
;;        renders (q-render <table>_pkey, G2-22b′; the target key column must not be text, whose key
;;        is on <col>__k).
;;
;; tcb-report class: checked.
;;   differential  checks/check-postgres.sh (the `postgres` flake check), Part L: over the seeded
;;                 dump checks/legacy/seed.tsv each audit counts exactly the hand-labelled violators,
;;                 each decoder outcome is the one its policy names (checks/legacy-audit.rkt,
;;                 untrusted), and on PostgreSQL 19 every clean row loads under the generated
;;                 constraints while every labelled violator is rejected with its labelled SQLSTATE
;;                 and constraint name (the schema-enforced leg).
;;   mutant        checks/mutants/QM-12.patch (the audit stops counting U verdicts); QM-12b (an
;;                 explicit is-null disjunct dropped) and LR-M (codec-ref's refuse treated as map)
;;                 are killed by the same leg.
;;
;; Kinds (closed key sets per kind; no silent defaults):
;;   row       {id kind policy why pred, table | columns, [informational], [pg_suffix]}: a predicate
;;             under 3VL over one row; "columns": ["t.c" …] instantiates `$col` per column. A
;;             predicate over a nullable column must state its NULL handling with is-null/not-null
;;             on that column (G2-DESIGN §4.2). Atoms: or and not is-null not-null, in (int
;;             literals, or ["vocab" T K V]: the V cells of the rows of T whose K equals the row's
;;             K), <= >= = != (int literal), and the decode-side domain atoms not-zero-date (LR-01's
;;             YEAR<>0 AND MONTH<>0 AND DAY<>0), year-ge, matches (a whole-string regex of literals,
;;             ASCII classes and bounded repeats, which reads the same in Racket and in PG under
;;             COLLATE "C"), lacks (no such substring) and enum-label (a declared ENUM label; the
;;             legacy '' is not one).
;;   unique    {id kind policy why keys mode [informational]}: rows whose key (key_c per text column,
;;             q-coll's coll-key, the one key function) collides with another row's; NULL keys never
;;             collide. mode pad-only (LR-08) counts only collisions whose raw values differ by
;;             trailing spaces alone.
;;   fk        {id kind policy why fks}: [t c rt rc] declared by the schema; a non-NULL c with no rt
;;             row whose rc equals it violates.
;;   variance  {id kind policy why table index input}: schema variance (LR-06). The input (e.g.
;;             name_unique) is whether the named unique index is in the schema; when it is, rows
;;             colliding under it violate (the dump contradicts the declared index).
;; Every row predicate (and the fk check, as `(or (is-null c) (in c (ids …)))`) is evaluated by the
;; one Q-IR interpreter (q-dom run-q-conc over a one-row relation): T when the row passes the
;; filter, F when it passes the negation, U otherwise. The domain atoms enter as decoded integer
;; facts compared to 1 (NULL when the cell is NULL), so the Kleene logic is q-interp's alone.
;; A verdict other than T is a violation (fail closed: `NOT (pred) OR (pred) IS NULL`).
;; Policies: refuse, quarantine, report, map_null (codec `map`: each violating column set to NULL;
;; only on nullable columns; the mapped row must pass). informational entries are `report` only.
;;
;; PG disposition per LR (lr-pg-disposition): none (informational, vocab, unique, variance),
;; type (every instance is `A(c)` on a NOT NULL c or `(or (is-null c) A(c))`, A a type atom:
;; not-zero-date on date/datetime/timestamp, enum-label, `in c (0 1)` on tinyint(1) -> boolean;
;; the PG type rejects the legacy value, no constraint), check, or fk. A CHECK is rendered
;; `CHECK ((p) IS TRUE)`, so U is rejected as in the audit.
;;
;; CLI:
;;   racket compiler/legacy.rkt --pg SCHEMA SHA256 DATABASE CONTRACT OUT-DIR
;;     writes schema_pg_legacy.sql (applied after q-compiler --pg-typed's DDL) and
;;     constraints_pg_legacy.tsv (lr, table, constraint, kind; one line per constraint)
;;   racket compiler/legacy.rkt --audit SCHEMA SHA256 DATABASE CONTRACT DUMP-DIR
;;     prints "LR-nn count N" per entry, then one "LR-nn table row verdict outcome" per violator
(require racket/list racket/string racket/port racket/file json
         "q-import.rkt" "q-schema.rkt"
         (only-in "q-dom.rkt" run-q-conc)
         (only-in "q-coll.rkt" coll-key rtrim-sp)
         (only-in "codec-ref.rkt" apply-decode-policy dres-kind dres-row))
(provide (struct-out tinfo) (struct-out lr) (struct-out lr-inst)
         (struct-out verdict-row) (struct-out lr-result)
         load-legacy split-outfile-records parse-outfile-record read-dump-dir
         audit-dump violator? lr-pg-disposition render-pg-legacy)

(define (fail fmt . a) (raise-user-error 'legacy (apply format fmt a)))

;; ---- tables ---------------------------------------------------------------
;; cols: imp-cols; raw: column -> source type string (tinyint(1) is boolean on PG);
;; unique: ((name . cols) …); fks: imp-fks; aux?: a contract-declared table not in the schema.
(struct tinfo (name cols raw primary unique fks aux?) #:transparent)
(define (tinfo-col ti c)
  (or (findf (lambda (x) (equal? (imp-col-name x) c)) (tinfo-cols ti))
      (fail "table ~a has no column ~a" (tinfo-name ti) c)))
(define (col-kind ti c) (car (imp-col-type (tinfo-col ti c))))
(define (bool-col? ti c)
  (regexp-match? #px"^\\s*tinyint\\(1\\)\\s*$" (string-downcase (hash-ref (tinfo-raw ti) c))))
(define (date-family? ti c) (and (memq (col-kind ti c) '(date datetime timestamp)) #t))
(define (text-col? ti c) (eq? (col-kind ti c) 'text))
(define (int-col? ti c) (eq? (col-kind ti c) 'int))

;; ---- contract -------------------------------------------------------------
;; kind: 'row 'unique 'fk 'variance. insts: row -> lr-insts; unique -> ((table col …) …);
;; fk -> ((t c rt rc) …); variance -> (table index input).
(struct lr (id kind policy why info? insts mode pg-suffix) #:transparent)
;; col: the instance column ($col, or the one column a table-form predicate mentions), else #f.
(struct lr-inst (table col pred) #:transparent)

(define (keys! h allowed required who)
  (unless (hash? h) (fail "~a: not an object" who))
  (for ([k (hash-keys h)])
    (unless (memq k allowed) (fail "~a: unknown key ~a" who k)))
  (for ([k required])
    (unless (hash-has-key? h k) (fail "~a: missing key ~a" who k))))

(define policies '("refuse" "quarantine" "map_null" "report"))
(define regex-ok
  #px"^(?:(?:[A-Za-z0-9-]|\\[(?:[A-Za-z0-9](?:-[A-Za-z0-9])?)+\\])(?:\\{[0-9]+(?:,[0-9]+)?\\})?)+$")

(define (subst p c)
  (cond [(equal? p "$col") c] [(pair? p) (map (lambda (x) (subst x c)) p)] [else p]))
(define (mentions-col? p)
  (and (pair? p) (or (equal? p "$col") (ormap (lambda (x) (or (equal? x "$col") (mentions-col? x))) p))))

;; the columns a predicate mentions (atom operands), in order, without duplicates
(define (pred-cols p)
  (remove-duplicates
   (let walk ([p p])
     (case (car p)
       [("or" "and" "not") (append-map walk (cdr p))]
       [else (list (cadr p))]))))

(define (check-shape tis ti p who)
  (define (col! c) (unless (string? c) (fail "~a: column ~s" who c)) (tinfo-col ti c) c)
  (define (int! n) (unless (exact-integer? n) (fail "~a: ~s is not an integer literal" who n)))
  (unless (and (list? p) (pair? p) (string? (car p))) (fail "~a: predicate ~s" who p))
  (define (arity n) (unless (= (length p) n) (fail "~a: ~a takes ~a operands" who (car p) (sub1 n))))
  (case (car p)
    [("or" "and") (unless (>= (length p) 3) (fail "~a: ~a needs two operands" who (car p)))
                  (for ([x (cdr p)]) (check-shape tis ti x who))]
    [("not") (arity 2) (check-shape tis ti (cadr p) who)]
    [("is-null" "not-null") (arity 2) (col! (cadr p))]
    [("in")
     (arity 3)
     (define c (col! (cadr p)))
     (unless (int-col? ti c) (fail "~a: in over the non-int column ~a" who c))
     (define m (caddr p))
     (cond
       [(and (list? m) (pair? m) (equal? (car m) "vocab"))
        (unless (= (length m) 4) (fail "~a: vocab is [\"vocab\" table key value]" who))
        (define vt (or (hash-ref tis (cadr m) #f) (fail "~a: vocab table ~a" who (cadr m))))
        (col! (caddr m)) (tinfo-col vt (caddr m))
        (unless (int-col? vt (cadddr m)) (fail "~a: vocab value column ~a is not int" who (cadddr m)))]
       [(and (list? m) (pair? m)) (for-each int! m)]
       [else (fail "~a: in needs a non-empty literal list or a vocab" who)])]
    [("<=" ">=" "=" "!=")
     (arity 3)
     (unless (int-col? ti (col! (cadr p))) (fail "~a: ~a over a non-int column" who (car p)))
     (int! (caddr p))]
    [("not-zero-date") (arity 2)
     (unless (date-family? ti (col! (cadr p))) (fail "~a: not-zero-date over a non-date column" who))]
    [("year-ge") (arity 3)
     (unless (date-family? ti (col! (cadr p))) (fail "~a: year-ge over a non-date column" who))
     (int! (caddr p))]
    [("matches") (arity 3)
     (unless (text-col? ti (col! (cadr p))) (fail "~a: matches over a non-text column" who))
     (unless (and (string? (caddr p)) (regexp-match? regex-ok (caddr p)))
       (fail "~a: regex ~s outside the portable subset" who (caddr p)))]
    [("lacks") (arity 3)
     (unless (text-col? ti (col! (cadr p))) (fail "~a: lacks over a non-text column" who))
     (unless (and (string? (caddr p)) (positive? (string-length (caddr p)))) (fail "~a: lacks needs a string" who))]
    [("enum-label") (arity 2)
     (unless (eq? (col-kind ti (col! (cadr p))) 'enum) (fail "~a: enum-label over a non-enum column" who))]
    [else (fail "~a: unknown predicate operator ~a" who (car p))]))

(define (check-pred tis ti p who)
  (check-shape tis ti p who)
  ;; NULL handling stated explicitly for every nullable column mentioned (G2-DESIGN §4.2)
  (for ([c (pred-cols p)] #:when (imp-col-nullable? (tinfo-col ti c)))
    (unless (let walk ([x p])
              (and (pair? x)
                   (or (and (member (car x) '("is-null" "not-null")) (equal? (cadr x) c))
                       (and (member (car x) '("or" "and" "not")) (ormap walk (cdr x))))))
      (fail "~a: nullable column ~a.~a without an explicit is-null/not-null" who (tinfo-name ti) c))))

;; schema-bytes: the schema.json bytes; contract: its parsed JSON. Returns (values tinfos lrs),
;; tinfos a hash name -> tinfo (schema tables plus aux tables).
(define (load-legacy schema-bytes sha db contract)
  (define tables (import-schema-bytes schema-bytes sha db #f))
  (define j (with-input-from-bytes schema-bytes read-json))
  (keys! contract '(source aux_tables legacy) '(legacy) "contract")
  (define base
    (for/list ([tb tables])
      (define jcols (hash-ref (hash-ref (hash-ref j 'tables) (string->symbol (imp-table-name tb))) 'columns))
      (tinfo (imp-table-name tb) (imp-table-cols tb)
             (for/hash ([c jcols]) (values (hash-ref c 'name) (hash-ref c 'type)))
             (imp-table-primary tb) (imp-table-unique tb) (imp-table-fks tb) #f)))
  (define aux
    (for/list ([(k v) (in-hash (hash-ref contract 'aux_tables (hash)))])
      (define n (symbol->string k))
      (when (findf (lambda (t) (equal? (tinfo-name t) n)) base) (fail "aux table ~a is a schema table" n))
      (unless (and (list? v) (pair? v)) (fail "aux table ~a: columns" n))
      (define cols
        (for/list ([c v])
          (keys! c '(name type nullable) '(name type nullable) (format "aux table ~a column" n))
          (define t (parse-mysql-type (hash-ref c 'type)))
          (unless (eq? (car t) 'int) (fail "aux table ~a: only int columns" n))
          (unless (boolean? (hash-ref c 'nullable)) (fail "aux table ~a: nullable" n))
          (imp-col (hash-ref c 'name) t (hash-ref c 'nullable) #f #f #f #f)))
      (tinfo n cols (for/hash ([c v]) (values (hash-ref c 'name) (hash-ref c 'type))) '() '() '() #t)))
  (define tis (for/hash ([t (append base aux)]) (values (tinfo-name t) t)))
  (define (table! n who) (or (hash-ref tis n #f) (fail "~a: no table ~a" who n)))
  (define entries (hash-ref contract 'legacy))
  (unless (list? entries) (fail "contract: legacy is not a list"))
  (define lrs
    (for/list ([e entries])
      (define id (and (hash? e) (hash-ref e 'id #f)))
      (unless (and (string? id) (regexp-match? #px"^LR-[0-9]{2}$" id)) (fail "contract: entry id ~s" id))
      (define kind (hash-ref e 'kind #f))
      (define policy (hash-ref e 'policy #f))
      (unless (member policy policies) (fail "~a: policy ~s" id policy))
      (define info? (hash-ref e 'informational #f))
      (unless (boolean? info?) (fail "~a: informational must be a boolean" id))
      (when (and info? (not (equal? policy "report"))) (fail "~a: an informational entry is report only" id))
      (when (and (not (equal? kind "row")) (equal? policy "map_null")) (fail "~a: map_null is for row entries" id))
      (define common '(id kind policy why informational))
      (case kind
        [("row")
         (keys! e (append common '(table columns pred pg_suffix)) '(id kind policy why pred) id)
         (define pred (hash-ref e 'pred))
         (define insts
           (cond
             [(and (hash-has-key? e 'columns) (not (hash-has-key? e 'table)))
              (unless (mentions-col? pred) (fail "~a: a columns entry's pred must use $col" id))
              (for/list ([tc (hash-ref e 'columns)])
                (define m (regexp-match #px"^([a-z_][a-z0-9_]*)\\.([a-z_][a-z0-9_]*)$" tc))
                (unless m (fail "~a: column ~s is not table.column" id tc))
                (lr-inst (cadr m) (caddr m) (subst pred (caddr m))))]
             [(and (hash-has-key? e 'table) (not (hash-has-key? e 'columns)))
              (when (mentions-col? pred) (fail "~a: $col needs columns" id))
              (define cs (begin (check-pred tis (table! (hash-ref e 'table) id) pred id) (pred-cols pred)))
              (list (lr-inst (hash-ref e 'table) (and (= (length cs) 1) (car cs)) pred))]
             [else (fail "~a: exactly one of table and columns" id)]))
         (for ([i insts])
           (define ti (table! (lr-inst-table i) id))
           (when (tinfo-aux? ti) (fail "~a: an aux table is not audited" id))
           (check-pred tis ti (lr-inst-pred i) id)
           (when (equal? policy "map_null")
             (unless (and (lr-inst-col i) (imp-col-nullable? (tinfo-col ti (lr-inst-col i))))
               (fail "~a: map_null needs one nullable column (~a)" id (lr-inst-table i)))))
         (define suf (hash-ref e 'pg_suffix #f))
         (unless (or (not suf) (and (string? suf) (regexp-match? #px"^[a-z][a-z0-9]*$" suf)))
           (fail "~a: pg_suffix ~s" id suf))
         (lr id 'row policy (hash-ref e 'why) info? insts #f suf)]
        [("unique")
         (keys! e (append common '(keys mode)) '(id kind policy why keys mode) id)
         (define mode (hash-ref e 'mode))
         (unless (member mode '("key" "pad-only")) (fail "~a: mode ~s" id mode))
         (define ks
           (for/list ([k (hash-ref e 'keys)])
             (unless (and (list? k) (>= (length k) 2) (andmap string? k)) (fail "~a: key ~s" id k))
             (define ti (table! (car k) id))
             (for ([c (cdr k)])
               (define ic (tinfo-col ti c))
               (when (and (text-col? ti c) (not (imp-col-collation ic))) (fail "~a: ~a.~a has no collation" id (car k) c))
               (unless (memq (col-kind ti c) '(int text)) (fail "~a: key column ~a.~a is not int or text" id (car k) c)))
             k))
         (lr id 'unique policy (hash-ref e 'why) info? ks (string->symbol mode) #f)]
        [("fk")
         (keys! e (append common '(fks)) '(id kind policy why fks) id)
         (define fks
           (for/list ([f (hash-ref e 'fks)])
             (unless (and (list? f) (= (length f) 4) (andmap string? f)) (fail "~a: fk ~s" id f))
             (define ti (table! (car f) id))
             (table! (caddr f) id)
             (unless (for/or ([k (tinfo-fks ti)])
                       (and (equal? (imp-fk-cols k) (list (cadr f))) (equal? (imp-fk-ref-table k) (caddr f))
                            (equal? (imp-fk-ref-cols k) (list (cadddr f)))))
               (fail "~a: the schema declares no foreign key ~s" id f))
             f))
         (lr id 'fk policy (hash-ref e 'why) info? fks #f #f)]
        [("variance")
         (keys! e (append common '(table index input)) '(id kind policy why table index input) id)
         (table! (hash-ref e 'table) id)
         (for ([k '(index input)])
           (unless (and (string? (hash-ref e k)) (regexp-match? #px"^[a-z_][a-z0-9_]*$" (hash-ref e k)))
             (fail "~a: ~a ~s" id k (hash-ref e k))))
         (lr id 'variance policy (hash-ref e 'why) info?
             (list (hash-ref e 'table) (hash-ref e 'index) (hash-ref e 'input)) #f #f)]
        [else (fail "~a: kind ~s" id kind)])))
  (define ids (map lr-id lrs))
  (unless (= (length ids) (length (remove-duplicates ids))) (fail "contract: duplicate entry id"))
  (values tis lrs))

;; ---- source dumps (SELECT … INTO OUTFILE, default FIELDS/LINES options) ------
;; Records end at an unescaped LF; fields at an unescaped TAB. Escapes: \N alone = NULL, \0 \b \n
;; \r \t \Z, and a backslash before any other character (TAB, LF, \ itself) is that character.
(define (split-outfile-records s)
  (define n (string-length s))
  (let loop ([i 0] [start 0] [acc '()])
    (cond
      [(= i n) (reverse (if (< start n) (cons (substring s start n) acc) acc))]
      [(char=? (string-ref s i) #\\)
       (when (= (add1 i) n) (fail "dump: a record ends in a lone backslash"))
       (loop (+ i 2) start acc)]
      [(char=? (string-ref s i) #\newline) (loop (add1 i) (add1 i) (cons (substring s start i) acc))]
      [else (loop (add1 i) start acc)])))

(define (parse-outfile-record rec ncols)
  (define n (string-length rec))
  (define fields
    (let loop ([i 0] [start 0] [acc '()])
      (cond
        [(= i n) (reverse (cons (substring rec start n) acc))]
        [(char=? (string-ref rec i) #\\)
         (when (= (add1 i) n) (fail "dump: a field ends in a lone backslash"))
         (loop (+ i 2) start acc)]
        [(char=? (string-ref rec i) #\tab) (loop (add1 i) (add1 i) (cons (substring rec start i) acc))]
        [else (loop (add1 i) start acc)])))
  (unless (= (length fields) ncols) (fail "dump: ~a fields where the table has ~a: ~s" (length fields) ncols rec))
  (for/list ([f fields])
    (if (equal? f "\\N")
        'null
        (let loop ([cs (string->list f)] [out '()])
          (cond
            [(null? cs) (list->string (reverse out))]
            [(char=? (car cs) #\\)
             (define e (cadr cs))
             (loop (cddr cs)
                   (cons (case e [(#\0) #\nul] [(#\b) #\backspace] [(#\n) #\newline] [(#\r) #\return]
                           [(#\t) #\tab] [(#\Z) (integer->char 26)] [(#\N) (fail "dump: \\N inside a field")]
                           [else e])
                         out))]
            [else (loop (cdr cs) (cons (car cs) out))])))))

;; a decoded row: column -> 'null | exact integer (int columns) | string (every other column)
(define (decode-row ti cells)
  (for/hash ([c (tinfo-cols ti)] [v cells])
    (values (imp-col-name c)
            (cond
              [(eq? v 'null) 'null]
              [(eq? (car (imp-col-type c)) 'int)
               (unless (regexp-match? #px"^-?[0-9]+$" v) (fail "dump: ~a.~a: ~s is not an integer" (tinfo-name ti) (imp-col-name c) v))
               (string->number v)]
              [else v]))))

;; dir/<table>.tsv for every schema and aux table -> hash table -> list of decoded rows, file order
(define (read-dump-dir dir tis)
  (for/hash ([(n ti) (in-hash tis)])
    (define f (build-path dir (string-append n ".tsv")))
    (unless (file-exists? f) (fail "dump: no ~a" f))
    (values n (for/list ([r (split-outfile-records (file->string f))])
                (decode-row ti (parse-outfile-record r (length (tinfo-cols ti))))))))

;; ---- verdicts ---------------------------------------------------------------
(define (date-parts ti c s)
  (define m (regexp-match (if (eq? (col-kind ti c) 'date)
                              #px"^([0-9]{4})-([0-9]{2})-([0-9]{2})$"
                              #px"^([0-9]{4})-([0-9]{2})-([0-9]{2}) [0-9]{2}:[0-9]{2}:[0-9]{2}(?:\\.[0-9]{1,6})?$")
                          s))
  (unless m (fail "dump: ~a.~a: ~s is not a ~a value" (tinfo-name ti) c s (col-kind ti c)))
  (map string->number (cdr m)))

;; one row-local predicate over one decoded row -> 'T | 'F | 'U, by q-interp under Q-conc.
;; vocab: hash table -> rows (the dump), for ["vocab" …] members.
(define (row-verdict ti p row dump)
  (define cols '())   ; reversed ((name type value) …)
  (define (add! type v)
    (define n (format "a~a" (length cols)))
    (set! cols (cons (list n type v) cols))
    n)
  (define (cell c) (hash-ref row c))
  (define (ref c) (add! (if (int-col? ti c) "int" "text") (cell c)))
  (define (fact c f) (let ([v (cell c)]) (add! "int" (if (eq? v 'null) 'null (f v)))))
  (define (fold op xs) (for/fold ([acc (car xs)]) ([x (cdr xs)]) (list op acc x)))
  (define (cp p)
    (case (car p)
      [("or") (fold 'or (map cp (cdr p)))]
      [("and") (fold 'and (map cp (cdr p)))]
      [("not") (list 'not (cp (cadr p)))]
      [("is-null") (list 'is-null (ref (cadr p)))]
      [("not-null") (list 'not-null (ref (cadr p)))]
      [("in")
       (define m (caddr p))
       (list 'in (ref (cadr p))
             (if (and (pair? m) (equal? (car m) "vocab"))
                 (let ([k (hash-ref row (caddr m))])
                   (for/list ([v (hash-ref dump (cadr m))]
                              #:when (and (not (eq? k 'null)) (equal? (hash-ref v (caddr m)) k)))
                     (hash-ref v (cadddr m))))
                 m))]
      [("<=" ">=" "=" "!=") (list (string->symbol (car p)) (ref (cadr p)) (caddr p))]
      [("not-zero-date")
       (list '= (fact (cadr p) (lambda (s) (if (memv 0 (date-parts ti (cadr p) s)) 0 1))) 1)]
      [("year-ge") (list '>= (fact (cadr p) (lambda (s) (car (date-parts ti (cadr p) s)))) (caddr p))]
      [("matches")
       (define rx (pregexp (caddr p)))
       (list '= (fact (cadr p) (lambda (s) (if (regexp-match-exact? rx s) 1 0))) 1)]
      [("lacks")
       (list '= (fact (cadr p) (lambda (s) (if (string-contains? s (caddr p)) 0 1))) 1)]
      [("enum-label")
       (define labels (cadr (imp-col-type (tinfo-col ti (cadr p)))))
       (list '= (fact (cadr p) (lambda (s) (if (member s labels) 1 0))) 1)]
      [else (fail "no row checker for ~a" (car p))]))
  (define q (cp p))
  (define cs (reverse cols))
  (define schema
    (parse-q-schema
     (hasheq 'tables (list (hasheq 'name "r"
                                   'columns (for/list ([c cs]) (hasheq 'name (car c) 'type (cadr c) 'not_null #f)))))))
  (define db (hash "r" (list (map caddr cs))))
  (cond
    [(pair? (run-q-conc `(filter ,q (scan "r")) db schema (hash))) 'T]
    [(pair? (run-q-conc `(filter (not ,q) (scan "r")) db schema (hash))) 'F]
    [else 'U]))

;; the audit counts every verdict but T (`NOT (pred) OR (pred) IS NULL`, G2-DESIGN §4.2)
(define (violator? v) (not (eq? v 'T)))

(define (k3-and3 vs) (cond [(memq 'F vs) 'F] [(memq 'U vs) 'U] [else 'T]))

;; one per audited row of the entry's tables: index is the row's 0-based position in its dump file;
;; outcome is codec-ref's dres (kind keep | refuse | drop | mapped | report).
(struct verdict-row (table index verdict outcome) #:transparent)
;; violators: the verdict-rows the audit counts; inputs: ((name . value) …) (variance only).
(struct lr-result (id policy violators rows inputs) #:transparent)

(define (codec-policy p) (case p [("map_null") 'map] [else (string->symbol p)]))

;; key groups of one table under key columns: hash key -> list of row indexes (NULL keys skipped)
(define (key-groups ti rows cs)
  (for/fold ([h (hash)]) ([r rows] [i (in-naturals)])
    (define vs (for/list ([c cs]) (hash-ref r c)))
    (if (memq 'null vs)
        h
        (hash-update h (for/list ([c cs] [v vs])
                         (if (text-col? ti c) (coll-key (imp-col-collation (tinfo-col ti c)) v) v))
                     (lambda (l) (cons i l)) '()))))

(define (collision-verdicts ti rows cs mode)
  (define bad (make-hasheqv))
  (for ([(k is) (in-hash (key-groups ti rows cs))] #:when (> (length is) 1))
    (for ([i is])
      (define raw (lambda (j) (for/list ([c cs]) (hash-ref (list-ref rows j) c))))
      (define trim (lambda (j) (for/list ([c cs] [v (raw j)]) (if (text-col? ti c) (rtrim-sp v) v))))
      (when (or (eq? mode 'key)
                (for/or ([j is]) (and (not (equal? (raw i) (raw j))) (equal? (trim i) (trim j)))))
        (hash-set! bad i #t))))
  (for/list ([i (in-range (length rows))]) (if (hash-ref bad i #f) 'F 'T)))

(define (audit-one tis l dump)
  (define pol (codec-policy (lr-policy l)))
  (define (decode t i v row [map-fn #f])
    (verdict-row t i v (apply-decode-policy pol v row #:map map-fn)))
  (define inputs '())
  (define rows
    (case (lr-kind l)
      [(row)
       (define tables (remove-duplicates (map lr-inst-table (lr-insts l))))
       (append*
        (for/list ([t tables])
          (define ti (hash-ref tis t))
          (define insts (filter (lambda (i) (equal? (lr-inst-table i) t)) (lr-insts l)))
          (for/list ([row (hash-ref dump t)] [i (in-naturals)])
            (define vs (for/list ([in insts]) (row-verdict ti (lr-inst-pred in) row dump)))
            (define bad (for/list ([in insts] [v vs] #:when (violator? v)) in))
            (define map-fn
              (lambda (r)
                (define m (for/fold ([r r]) ([in bad]) (hash-set r (lr-inst-col in) 'null)))
                (for ([in insts])
                  (unless (eq? (row-verdict ti (lr-inst-pred in) m dump) 'T)
                    (fail "~a: map_null leaves ~a row ~a in violation" (lr-id l) t i)))
                m))
            (decode t i (k3-and3 vs) row map-fn))))]
      [(unique)
       (append*
        (for/list ([k (lr-insts l)])
          (define ti (hash-ref tis (car k)))
          (define rs (hash-ref dump (car k)))
          (for/list ([v (collision-verdicts ti rs (cdr k) (lr-mode l))] [r rs] [i (in-naturals)])
            (decode (car k) i v r))))]
      [(fk)
       (append*
        (for/list ([f (lr-insts l)])
          (define ti (hash-ref tis (car f)))
          (define ids (for/list ([r (hash-ref dump (caddr f))] #:unless (eq? (hash-ref r (cadddr f)) 'null))
                        (hash-ref r (cadddr f))))
          (define p `("or" ("is-null" ,(cadr f)) ("in" ,(cadr f) ,ids)))
          (for/list ([r (hash-ref dump (car f))] [i (in-naturals)])
            (decode (car f) i (row-verdict ti p r dump) r))))]
      [(variance)
       (define-values (t ix input) (apply values (lr-insts l)))
       (define ti (hash-ref tis t))
       (define u (assoc ix (tinfo-unique ti)))
       (set! inputs (list (cons input (and u #t))))
       (define rs (hash-ref dump t))
       (for/list ([v (if u (collision-verdicts ti rs (cdr u) 'key) (map (lambda (_) 'T) rs))] [r rs] [i (in-naturals)])
         (decode t i v r))]))
  (lr-result (lr-id l) (lr-policy l) (filter (lambda (r) (violator? (verdict-row-verdict r))) rows) rows inputs))

;; dump: read-dump-dir's hash. Returns one lr-result per entry, contract order.
(define (audit-dump tis lrs dump)
  (for/list ([l lrs]) (audit-one tis l dump)))

;; ---- PostgreSQL constraints -------------------------------------------------
(define (type-atom? ti p)
  (case (car p)
    [("not-zero-date") (date-family? ti (cadr p))]
    [("enum-label") #t]
    [("in") (and (bool-col? ti (cadr p)) (list? (caddr p)) (not (equal? (car (caddr p)) "vocab"))
                 (equal? (sort (remove-duplicates (caddr p)) <) '(0 1)))]
    [else #f]))
(define (type-shaped? ti p)
  (define (on? a c) (and (type-atom? ti a) (equal? (cadr a) c)))
  (or (and (type-atom? ti p) (not (imp-col-nullable? (tinfo-col ti (cadr p)))))
      (and (equal? (car p) "or") (= (length p) 3)
           (let ([a (cadr p)] [b (caddr p)])
             (or (and (equal? (car a) "is-null") (on? b (cadr a)))
                 (and (equal? (car b) "is-null") (on? a (cadr b))))))))
(define (vocab-pred? p)
  (and (pair? p)
       (or (and (equal? (car p) "in") (pair? (caddr p)) (equal? (car (caddr p)) "vocab"))
           (and (member (car p) '("or" "and" "not")) (ormap vocab-pred? (cdr p))))))

;; 'none | 'type | 'check | 'fk
(define (lr-pg-disposition tis l)
  (case (lr-kind l)
    [(fk) 'fk]
    [(unique variance) 'none]
    [else
     (define ds
       (remove-duplicates
        (for/list ([i (lr-insts l)])
          (define ti (hash-ref tis (lr-inst-table i)))
          (cond [(lr-info? l) 'none]
                [(vocab-pred? (lr-inst-pred i)) 'none]
                [(type-shaped? ti (lr-inst-pred i)) 'type]
                [else 'check]))))
     (unless (= (length ds) 1) (fail "~a: mixed PG disposition ~a" (lr-id l) ds))
     (car ds)]))

(define (pg-ident s)
  (unless (and (regexp-match? #px"^[a-z_][a-z0-9_]*$" s) (<= (bytes-length (string->bytes/utf-8 s)) 63))
    (fail "PG identifier ~s" s))
  (format "\"~a\"" s))
(define (pg-str s) (string-append "'" (string-replace s "'" "''") "'"))

(define (pg-pred ti p)
  (define (c) (pg-ident (cadr p)))
  (case (car p)
    [("or") (string-append "(" (string-join (map (lambda (x) (pg-pred ti x)) (cdr p)) " OR ") ")")]
    [("and") (string-append "(" (string-join (map (lambda (x) (pg-pred ti x)) (cdr p)) " AND ") ")")]
    [("not") (format "(NOT ~a)" (pg-pred ti (cadr p)))]
    [("is-null") (format "(~a IS NULL)" (c))]
    [("not-null") (format "(~a IS NOT NULL)" (c))]
    [else
     (cond
       ;; the PG type cannot hold the legacy value: T on every non-NULL value, U on NULL
       [(type-atom? ti p) (format "(~a IS NOT NULL OR NULL)" (c))]
       [(bool-col? ti (cadr p)) (fail "no PG rendering of ~s over the boolean ~a" p (cadr p))]
       [else
        (case (car p)
          [("in") (format "(~a IN (~a))" (c) (string-join (map number->string (caddr p)) ", "))]
          [("<=" ">=" "=") (format "(~a ~a ~a)" (c) (car p) (caddr p))]
          [("!=") (format "(~a <> ~a)" (c) (caddr p))]
          [("year-ge") (format "(EXTRACT(YEAR FROM ~a) >= ~a)" (c) (caddr p))]
          [("matches") (format "((~a COLLATE \"C\") ~~ ~a)" (c) (pg-str (string-append "^" (caddr p) "$")))]
          [("lacks") (format "(strpos(~a, ~a) = 0)" (c) (pg-str (caddr p)))]
          [else (fail "no PG rendering of ~s" p)])])]))

(define (suffix l) (or (lr-pg-suffix l) (string-downcase (string-replace (lr-id l) "-" ""))))

;; Returns (values sql rows): rows are (lr table constraint kind), kind "fk" | "check".
(define (render-pg-legacy tis lrs)
  (define fks '()) (define checks '())
  (for ([l lrs])
    (case (lr-pg-disposition tis l)
      [(fk)
       (for ([f (lr-insts l)])
         (define-values (t c rt rc) (apply values f))
         (unless (equal? (tinfo-primary (hash-ref tis rt)) (list rc))
           (fail "~a: the target ~a.~a is not ~a's primary key" (lr-id l) rt rc rt))
         ;; G2-22b′: the typed DDL renders the primary key (a text key column is keyed on <col>__k)
         (unless (for/or ([c (tinfo-cols (hash-ref tis rt))])
                   (and (equal? (imp-col-name c) rc) (not (eq? (car (imp-col-type c)) 'text))))
           (fail "~a: the target ~a.~a is a text key, keyed on ~a__k by the typed DDL" (lr-id l) rt rc rc))
         (define n (string-append c "__" (suffix l)))
         (set! fks (cons (list (lr-id l) t n "fk"
                               (format "ALTER TABLE ~a ADD CONSTRAINT ~a FOREIGN KEY (~a) REFERENCES ~a (~a);"
                                       (pg-ident t) (pg-ident n) (pg-ident c) (pg-ident rt) (pg-ident rc)))
                         fks)))]
      [(check)
       (for ([i (lr-insts l)])
         (define ti (hash-ref tis (lr-inst-table i)))
         (define n (string-append (or (lr-inst-col i) (lr-inst-table i)) "__" (suffix l)))
         (set! checks (cons (list (lr-id l) (lr-inst-table i) n "check"
                                  (format "ALTER TABLE ~a ADD CONSTRAINT ~a CHECK ((~a) IS TRUE);"
                                          (pg-ident (lr-inst-table i)) (pg-ident n) (pg-pred ti (lr-inst-pred i))))
                            checks)))]
      [else (void)]))
  (define all (append (reverse fks) (reverse checks)))
  (define names (map (lambda (r) (cons (cadr r) (caddr r))) all))
  (unless (= (length names) (length (remove-duplicates names))) (fail "duplicate PG constraint name"))
  (values (string-append "-- compiler/legacy.rkt (G2-28′): legacy-row constraints, after the typed DDL\n"
                         (string-append* (for/list ([r all]) (string-append (list-ref r 4) "\n"))))
          (map (lambda (r) (take r 4)) all)))

;; ---- G2-35′: in-SQL vs row-local classification ---------------------------------
;; (G2-DAG-PG row G2-35′; G2-DESIGN §4.5, Critic C1, C9.) Same `checked` row as the rest of this
;; module, with a second differential and mutant: the hand-labelled fixture
;; checks/legacy/classify.json, compared by checks/legacy-cite-diff.rkt in check-postgres.sh Part C,
;; and checks/mutants/LR-M2.patch (a filter use classified row-local), killed there.
;; A use of an assumption is in-SQL when one of its columns (or a parameter it refines) is read by a
;; query operator other than a projection: filter, join or left-join ON, distinct, group-sum and
;; group (keys, dependent columns, aggregated columns), fixpoint, order-by, limit, keyset. A
;; projection only carries values to the decoded output, where decode guards see them. Columns are
;; followed through renames and joins by their origins (table . column), resolved with q-interp's own
;; column helpers. Inside a fixpoint every column of every table it scans is used (dedupe compares
;; whole rows; fail closed). An assumption none of whose columns is read in SQL is row-local.
(require racket/match
         (only-in "q-interp.rkt" op-sym resolve-single-col parse-project-item join-output-cols
                  resolve-join-col col-index-and-spec order-spec row-expand group-cols)
         (only-in "q-schema.rkt" q-table-cols q-col-name schema-table))
(provide legacy-q-schema query-sql-uses lr-columns classify-assumption)

;; tinfos -> the q-schema the Q-IR obligations are typed against: int family -> int, ENUM -> enum
;; (declaration order), every other type -> text (Q-sym's integer encoding); NULL as declared.
(define (legacy-q-schema tis)
  (parse-q-schema
   (hasheq 'tables
           (for/list ([n (sort (hash-keys tis) string<?)])
             (define ti (hash-ref tis n))
             (hasheq 'name n
                     'columns (for/list ([c (tinfo-cols ti)])
                                (define t (imp-col-type c))
                                (define base (hasheq 'name (imp-col-name c) 'not_null (not (imp-col-nullable? c))))
                                (case (car t)
                                  [(int) (hash-set base 'type "int")]
                                  [(enum) (hash-set (hash-set base 'type "enum") 'labels (cadr t))]
                                  [else (hash-set base 'type "text")])))))))

;; q: a Q-IR query; param-lrs: hash param name -> LR id (a parameter whose values an LR refines).
;; Returns the origins read in SQL: (table . column) and (param . name), without duplicates.
(define (query-sql-uses q qs param-lrs)
  (define used '())
  (define (use! os) (set! used (append os used)))
  (define (pname n) (if (symbol? n) (symbol->string n) n))
  ;; refs of an expression -> origins, through resolve (ref -> origin list)
  (define (expr-uses e resolve)
    (let walk ([e e])
      (cond
        [(or (boolean? e) (exact-integer? e) (eq? e 'null) (equal? e "null")) '()]
        [(and (pair? e) (eq? (op-sym (car e)) 'param))
         (if (hash-has-key? param-lrs (pname (cadr e))) (list (cons 'param (pname (cadr e)))) '())]
        [(and (pair? e) (eq? (op-sym (car e)) 'collate)) (walk (cadr e))]
        [(and (pair? e) (memq (op-sym (car e)) '(row< row>)))
         (walk (row-expand (op-sym (car e)) (cadr e) (caddr e)))]
        [(and (pair? e) (eq? (op-sym (car e)) 'in)) (append (walk (cadr e)) (append-map walk (caddr e)))]
        [(and (pair? e) (memq (op-sym (car e)) '(not and or is-null not-null = != < <= > >= contains)))
         (append-map walk (cdr e))]
        [else (resolve e)])))
  (define (all-origins prov) (apply append prov))
  (define (scanned-tables n)
    (let walk ([n n])
      (cond [(and (pair? n) (eq? (op-sym (car n)) 'scan) (string? (cadr n))) (list (cadr n))]
            [(pair? n) (append-map walk (filter pair? (cdr n)))]
            [else '()])))
  ;; go: node, ctes (name -> (cols . prov)) -> (values cols prov); prov per column: origin list
  (define (go n ctes)
    (match n
      [(list (app op-sym 'scan) t)
       (define cte (assoc t ctes))
       (if cte
           (values (cadr cte) (cddr cte))
           (let ([cols (q-table-cols (schema-table qs t))])
             (values cols (for/list ([c cols]) (list (cons t (q-col-name c)))))))]
      [(list (app op-sym 'filter) pred rel)
       (define-values (cols prov) (go rel ctes))
       (use! (expr-uses pred (lambda (r) (let-values ([(i _c) (resolve-single-col r cols)]) (list-ref prov i)))))
       (values cols prov)]
      [(list (app op-sym 'project) items rel)
       (define-values (cols prov) (go rel ctes))
       (for/lists (cs ps) ([it items])
         (define-values (i c) (parse-project-item it cols))
         (values c (list-ref prov i)))]
      [(list (app op-sym (or 'join 'left-join)) l r on)
       (define-values (lc lp) (go l ctes))
       (define-values (rc rp) (go r ctes))
       (use! (expr-uses on (lambda (x) (let-values ([(side i _c) (resolve-join-col x lc rc)])
                                         (list-ref (if (eq? side 'left) lp rp) i)))))
       (values (join-output-cols lc rc) (append lp rp))]
      [(list (app op-sym 'distinct) rel)
       (define-values (cols prov) (go rel ctes))
       (use! (all-origins prov))
       (values cols prov)]
      [(list (app op-sym 'group-sum) keys s alias rel)
       (define-values (cols prov) (go rel ctes))
       (define (p k) (let-values ([(i _c) (col-index-and-spec cols k)]) (list-ref prov i)))
       (use! (append-map p (cons s keys)))
       (values (append (for/list ([k keys]) (let-values ([(_i c) (col-index-and-spec cols k)]) c))
                       (list (let-values ([(_i c) (col-index-and-spec cols s)]) c)))
               (append (map p keys) (list (p s))))]
      [(list (app op-sym 'group) keys deps aggs rel)
       (define-values (cols prov) (go rel ctes))
       (define (p k) (let-values ([(i _c) (col-index-and-spec cols k)]) (list-ref prov i)))
       (define agg-prov (for/list ([a aggs]) (match a [(list _ (list _ c)) (p c)] [_ '()])))
       (use! (append (append-map p keys) (append-map p deps) (apply append agg-prov)))
       (values (group-cols keys deps aggs cols) (append (map p keys) (map p deps) agg-prov))]
      [(list (app op-sym 'union-all) l r)
       (define-values (lc lp) (go l ctes))
       (define-values (_rc rp) (go r ctes))
       (values lc (map append lp rp))]
      [(list (app op-sym 'fixpoint) name base step)
       (define-values (bc _bp) (go base ctes))
       (define every (for*/list ([t (remove-duplicates (append (scanned-tables base) (scanned-tables step)))]
                                 #:unless (or (equal? t name) (assoc t ctes))
                                 [c (q-table-cols (schema-table qs t))])
                       (cons t (q-col-name c))))
       (use! every)
       (values bc (for/list ([_c bc]) every))]
      [(list (app op-sym 'order-by) keys rel) (ordered keys rel ctes)]
      [(list (app op-sym 'limit) _n (list (app op-sym 'order-by) keys rel)) (ordered keys rel ctes)]
      [(list (app op-sym 'keyset) keys _cur _n _probe rel) (ordered keys rel ctes)]
      [_ (fail "query-sql-uses: no classification for ~s" n)]))
  (define (ordered keys rel ctes)
    (define-values (cols prov) (go rel ctes))
    (use! (append-map (lambda (k) (list-ref prov (car k))) (order-spec keys cols)))
    (values cols prov))
  (go q '())
  (remove-duplicates used))

;; the (table . column) origins an LR entry speaks about
(define (lr-columns tis l)
  (remove-duplicates
   (case (lr-kind l)
     [(row) (for*/list ([i (lr-insts l)] [c (pred-cols (lr-inst-pred i))]) (cons (lr-inst-table i) c))]
     [(unique) (for*/list ([k (lr-insts l)] [c (cdr k)]) (cons (car k) c))]
     [(fk) (append* (for/list ([f (lr-insts l)]) (list (cons (car f) (cadr f)) (cons (caddr f) (cadddr f)))))]
     [(variance)
      (define-values (t ix _in) (apply values (lr-insts l)))
      (define u (assoc ix (tinfo-unique (hash-ref tis t))))
      (if u (for/list ([c (cdr u)]) (cons t c)) '())])))

;; 'in-sql | 'row-local, for one LR against the SQL uses of one query; param-lrs as above
(define (classify-assumption tis l uses param-lrs)
  (define cols (lr-columns tis l))
  (if (for/or ([o uses])
        (if (eq? (car o) 'param)
            (equal? (hash-ref param-lrs (cdr o) #f) (lr-id l))
            (member o cols)))
      'in-sql
      'row-local))

;; ---- CLI ----------------------------------------------------------------------
(module+ main
  (define (load schema sha db contract)
    (load-legacy (call-with-input-file schema port->bytes) sha db (call-with-input-file contract read-json)))
  (define (outcome-name r) (symbol->string (dres-kind (verdict-row-outcome r))))
  (define (tsv l) (string-append (string-join l "\t") "\n"))
  (define (cmd-pg schema sha db contract dir)
    (define-values (tis lrs) (load schema sha db contract))
    (define-values (sql rows) (render-pg-legacy tis lrs))
    (make-directory* dir)
    (display-to-file sql (build-path dir "schema_pg_legacy.sql") #:exists 'replace)
    (display-to-file (string-append* (map tsv rows)) (build-path dir "constraints_pg_legacy.tsv") #:exists 'replace))
  (define (cmd-audit schema sha db contract dir)
    (define-values (tis lrs) (load schema sha db contract))
    (define res (audit-dump tis lrs (read-dump-dir dir tis)))
    (for ([r res])
      (printf "~a count ~a~a\n" (lr-result-id r) (length (lr-result-violators r))
              (string-append* (for/list ([i (lr-result-inputs r)]) (format " ~a=~a" (car i) (if (cdr i) "true" "false"))))))
    (for* ([r res] [v (lr-result-violators r)])
      (printf "~a ~a ~a ~a ~a\n" (lr-result-id r) (verdict-row-table v) (verdict-row-index v)
              (verdict-row-verdict v) (outcome-name v))))
  (define v (vector->list (current-command-line-arguments)))
  (cond
    [(and (= (length v) 6) (equal? (car v) "--pg")) (apply cmd-pg (cdr v))]
    [(and (= (length v) 6) (equal? (car v) "--audit")) (apply cmd-audit (cdr v))]
    [else (fail "usage: legacy.rkt --pg|--audit SCHEMA SHA256 DATABASE CONTRACT DIR")]))

;; ---------------------------------------------------------------------------
;; Unit tests (the seeded audit and the PG leg run in checks/check-postgres.sh Part L)
;; ---------------------------------------------------------------------------
(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path fixture "test-fixtures/q-import-schema.json")
  (define-runtime-path contract-path "../checks/legacy/contract.json")
  (define bs (call-with-input-file fixture port->bytes))
  (define sha (string-append* (for/list ([b (sha256-bytes bs)]) (string-append (if (< b 16) "0" "") (number->string b 16)))))
  (define contract (call-with-input-file contract-path read-json))
  (define-values (tis lrs) (load-legacy bs sha "tenant" contract))

  ;; OUTFILE shape: records end at an unescaped LF, fields at an unescaped TAB; \N alone is NULL.
  (check-equal? (split-outfile-records "a\tb\nc\\\nd\te\n") '("a\tb" "c\\\nd\te"))
  (check-equal? (parse-outfile-record "1\t\\N\ta\\tb\\\\c\\\td\t\tN" 5)
                (list "1" 'null "a\tb\\c\td" "" "N"))
  (check-exn #rx"inside a field" (lambda () (parse-outfile-record "\\N\\N" 1)))
  (check-exn #rx"2 fields where the table has 3" (lambda () (parse-outfile-record "1\t2" 3)))
  (check-exn #rx"lone backslash" (lambda () (split-outfile-records "a\\")))

  ;; the contract's entries and their PG dispositions
  (check-equal? (for/list ([l lrs]) (cons (lr-id l) (lr-pg-disposition tis l)))
                '(("LR-01" . type) ("LR-02" . none) ("LR-03" . type) ("LR-04" . none) ("LR-05" . none)
                  ("LR-06" . none) ("LR-07" . fk) ("LR-08" . none) ("LR-09" . check) ("LR-10" . check)
                  ("LR-11" . check) ("LR-12" . check) ("LR-14" . type) ("LR-15" . check)))
  (define-values (sql crows) (render-pg-legacy tis lrs))
  (check-equal? (length crows) 9)
  (check-regexp-match
   (regexp-quote "ALTER TABLE \"issue\" ADD CONSTRAINT \"state__lr11\" CHECK (((\"state\" IN (1, 0, -1, -2, -3, -4, -6))) IS TRUE);")
   sql)
  (check-regexp-match #rx"\"project_id__lr07\" FOREIGN KEY \\(\"project_id\"\\) REFERENCES \"project\" \\(\"id\"\\)" sql)
  ;; G2-22b′: the FK's target key is the typed DDL's (q-render <table>_pkey), not rendered here
  (check-false (regexp-match? #rx"PRIMARY KEY" sql))
  (check-equal? (tinfo-primary (hash-ref tis "project")) '("id"))

  ;; contract rejections: closed keys, explicit NULL handling, policy constraints, portable regex,
  ;; declared foreign keys
  (define (entry e) (hash 'legacy (list e)))
  (define (rejects rx e) (check-exn rx (lambda () (load-legacy bs sha "tenant" (entry e)))))
  (define row11 (hash 'id "LR-11" 'kind "row" 'table "issue" 'policy "refuse" 'why "w"
                      'pred '("in" "state" (1 0))))
  (rejects #rx"unknown key extra" (hash-set row11 'extra 1))
  (rejects #rx"without an explicit is-null/not-null"
           (hash-set row11 'pred '("matches" "uuid" "[0-9]{2}")))
  (rejects #rx"map_null needs one nullable column" (hash-set row11 'policy "map_null"))
  (rejects #rx"informational entry is report only" (hash-set row11 'informational #t))
  (rejects #rx"outside the portable subset"
           (hash-set row11 'pred '("or" ("is-null" "uuid") ("matches" "uuid" "a|b"))))
  (rejects #rx"declares no foreign key"
           (hash 'id "LR-07" 'kind "fk" 'policy "quarantine" 'why "w" 'fks '(("issue" "status" "project" "id"))))
  (rejects #rx"a columns entry's pred must use \\$col"
           (hash 'id "LR-03" 'kind "row" 'columns '("issue.state") 'policy "refuse" 'why "w" 'pred '("in" "state" (1))))

  ;; audits over a small dump: verdicts T / F / U through q-interp, decoder outcomes through codec-ref
  (define dir (make-temporary-file "legacy~a" 'directory))
  (define (cols t) (length (tinfo-cols (hash-ref tis t))))
  (define (blank t) (make-list (cols t) "\\N"))
  (define (issue-row id status state rep project)
    (define r (list->vector (blank "issue")))
    (vector-set! r 0 (number->string id)) (vector-set! r 3 status) (vector-set! r 4 (number->string state))
    (vector-set! r 5 "1") (vector-set! r 8 rep) (vector-set! r 17 (number->string project))
    (string-join (vector->list r) "\t"))
  (define rows
    (hash "issue" (list (issue-row 1 "1" 1 "2024-01-02" 1)     ; clean
                        (issue-row 2 "9" 9 "0000-00-00" 1)     ; LR-02 F, LR-11 F, LR-01 map_null
                        (issue-row 3 "5" 1 "\\N" 2)            ; LR-02 U (vocab of 2 holds NULL)
                        (issue-row 4 "\\N" 1 "0202-05-01" 7))  ; LR-15 F, LR-07 orphan
          "project" (list "1\tGI\t0\t\\N\t\\N\t\\N\t\\N\t\\N" "2\tG%\t2\t\\N\t\t\\N\t\\N\t\\N")
          "issue_status_vocab" (list "1\t1" "2\t\\N")))
  (for ([t (hash-keys tis)])
    (display-to-file (string-append* (for/list ([r (hash-ref rows t '())]) (string-append r "\n")))
                     (build-path dir (string-append t ".tsv"))))
  (define dump (read-dump-dir dir tis))
  (define res (for/hash ([r (audit-dump tis lrs dump)]) (values (lr-result-id r) r)))
  (define (viol id) (for/list ([v (lr-result-violators (hash-ref res id))])
                      (list (verdict-row-table v) (verdict-row-index v) (verdict-row-verdict v)
                            (dres-kind (verdict-row-outcome v)))))
  (check-equal? (viol "LR-02") '(("issue" 1 F refuse) ("issue" 2 U refuse)))
  (check-equal? (viol "LR-01") '(("issue" 1 F mapped)))
  (check-equal? (hash-ref (dres-row (verdict-row-outcome (car (lr-result-violators (hash-ref res "LR-01"))))) "reported_on")
                'null)
  (check-equal? (viol "LR-15") '(("issue" 3 F refuse)))
  (check-equal? (viol "LR-07") '(("issue" 3 F drop)))
  (check-equal? (viol "LR-11") '(("issue" 1 F refuse)))
  (check-equal? (viol "LR-09") '(("project" 1 F refuse)))
  (check-equal? (viol "LR-03") '(("project" 1 F refuse)))
  (check-equal? (viol "LR-14") '(("project" 1 F refuse)))
  (check-equal? (viol "LR-12") '())
  (check-equal? (lr-result-inputs (hash-ref res "LR-06")) '(("name_unique" . #t)))
  ;; LR-06 on a tenant without the index: input false, nothing counted
  (define tis2 (hash-set tis "issue" (struct-copy tinfo (hash-ref tis "issue") [unique '()])))
  (define r6 (car (audit-dump tis2 (filter (lambda (l) (equal? (lr-id l) "LR-06")) lrs) dump)))
  (check-equal? (lr-result-inputs r6) '(("name_unique" . #f)))
  (check-equal? (lr-result-violators r6) '())
  ;; a malformed dump value is an error, never a verdict
  (display-to-file (string-append (issue-row 5 "1" 1 "2024-13" 1) "\n") (build-path dir "issue.tsv") #:exists 'replace)
  (check-exn #rx"is not a date value"
             (lambda () (audit-dump tis (filter (lambda (l) (equal? (lr-id l) "LR-01")) lrs) (read-dump-dir dir tis))))
  (delete-directory/files dir)

  ;; G2-35′ classifier (the hand-labelled differential is checks/legacy/classify.json, Part C)
  (define qs (legacy-q-schema tis))
  (define (cls q id [pl (hash)])
    (classify-assumption tis (findf (lambda (l) (equal? (lr-id l) id)) lrs) (query-sql-uses q qs pl) pl))
  (check-equal? (cls '("project" ("id" "state") ("scan" "issue")) "LR-11") 'row-local)
  (check-equal? (cls '("project" ("id") ("filter" ("=" "state" 1) ("scan" "issue"))) "LR-11") 'in-sql)
  (check-equal? (cls '("filter" ("=" "st" 1) ("project" (("as" "state" "st")) ("scan" "issue"))) "LR-11") 'in-sql)
  (check-equal? (cls '("group" ("project_id") () (("n" ("count"))) ("scan" "issue")) "LR-11") 'row-local)
  (check-equal? (cls '("group" () () (("m" ("max" "state"))) ("scan" "issue")) "LR-11") 'in-sql)
  (check-equal? (cls '("project" ("id") ("filter" ("contains" "name" ("param" "code" "text")) ("scan" "issue")))
                     "LR-09" (hash "code" "LR-09"))
                'in-sql)
  (check-exn #rx"no classification" (lambda () (query-sql-uses '("bogus" ("scan" "issue")) qs (hash)))))
