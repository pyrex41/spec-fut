#lang racket/base
;; q-import (G2-19; G2-DESIGN §3.3, §3.9, §4.2; DSL-KERNEL K4; Critic C9, C14, C20): the typed import
;; of the MySQL DDL schema, in the schema.json / schema-fg-config.json format, and the L4.2 judgments
;; on a table's refinements and legacy predicates.
;;
;; tcb-report class: checked.
;;   differential  checks/check-q-import.sh: the source DDL, rendered from the raw schema JSON by an
;;                 independent harness (checks/q-import-diff.rkt), is loaded into the sandbox MySQL
;;                 8.0.46; every imported column fact (COLUMN_TYPE, IS_NULLABLE, CHARACTER_SET_NAME,
;;                 COLLATION_NAME) must equal information_schema.COLUMNS.
;;   mutant        checks/mutants/QI-1.patch: one nullable flag flipped.
;;   unchecked     the key facts (primary, unique, FK incl. ON DELETE) and defaults are parsed and
;;                 exported but NOT cross-checked by the differential; they stay unchecked until the
;;                 row that consumes them (G2S-07 / G2-27) adds their differential and mutant.
;;
;; Import (import-schema):
;;   - table, column, key and FK names must be identifiers ([A-Za-z_][A-Za-z0-9_$]{0,63}), else refused;
;;   - the input bytes must hash to the declared sha256 (the `database` form's pin), else refused;
;;   - closed type list: int family (tinyint smallint mediumint int bigint, signed or unsigned, any
;;     display width), varchar(n) char(n), tinytext text mediumtext longtext, enum('..',..),
;;     decimal(p,s), double / float (optionally (M,D)), date, datetime[(fsp)], timestamp[(fsp)], json.
;;     Anything else (time, year, binary, varbinary, blob, bit, set, geometry, ...) is rejected;
;;   - closed collation list (known-collations). utf8mb4_0900_bin and the `binary` charset/collation
;;     are rejected (C20: 0900_bin is NO PAD and unmodelled); any other unknown collation is rejected;
;;   - collation resolution (§3.3), for the text family (char, varchar, *text, enum): a column with
;;     collation null takes its charset's table collation, a table with collation null takes its
;;     charset's default (utf8mb3 -> utf8mb3_general_ci, latin1 -> latin1_swedish_ci). A null
;;     collation on a utf8mb4 table is refused (its default is server-dependent). A column with a
;;     collation and a null charset takes the collation's charset;
;;   - facts kept: database, primary key, unique keys, foreign keys (parsed from `raw`), defaults (raw).
;;
;; L4.2 (DSL-KERNEL K4: "q-import rejects a refinement that widens, a nullable column that is neither
;; option nor covered by legacy"), as used by compiler/lang/g2s-decl.rkt for the Shen leg:
;;   - legacy-covers? P C: P states NULL handling for C explicitly, i.e. contains (is-null C) or
;;     (not-null C). A predicate that merely mentions C does not cover it (this tightens the M1a
;;     approximation, G2S-LANGUAGE D8; DECIDE orchestrator note 2026-12-10d must-fail 1);
;;   - narrows? TYPES T' T: T' denotes a subset of T's values in T's storage family (int ranges,
;;     enum codes inside an int range, text of the same charset and collation and no longer, the
;;     same date/time/json/decimal/float). An (option T') refine of a column whose T' does not narrow
;;     the column type is rejected (must-fail 2).
;;
;; CLI:
;;   racket compiler/q-import.rkt SCHEMA SHA256 DATABASE [TABLE ...]
;;     prints one line per imported column (table, column, COLUMN_TYPE, nullable, charset, collation)
;;   racket compiler/q-import.rkt --g2s-columns SCHEMA SHA256 DATABASE TABLE ...
;;     prints each table's (columns (c T null|not-null) ...) form in the DSL (the facts the M1a
;;     (columns ...) provision stands in for)
(require racket/list racket/string racket/port json)
(provide (struct-out imp-col) (struct-out imp-table) (struct-out imp-fk)
         known-collations import-schema import-schema-bytes import-table-names
         parse-mysql-type column-type-string text-family? resolve-collation
         col->dsl-type g2s-columns-form
         legacy-covers? narrows? l42-judge)

;; type: (list 'int bits unsigned?) | (list 'text kind len) kind in char varchar tinytext text mediumtext
;;       longtext | (list 'enum labels) | (list 'decimal p s unsigned?) | (list 'float bits md)
;;       | '(date) | (list 'datetime fsp) | (list 'timestamp fsp) | '(json)
(struct imp-col (name type nullable? charset collation default auto-increment?) #:transparent)
(struct imp-fk (name cols ref-table ref-cols on-delete) #:transparent)
(struct imp-table (database name cols primary unique fks charset collation) #:transparent)

(define (fail fmt . a) (raise-user-error 'q-import (apply format fmt a)))

;; charset -> its collations admitted (closed). The first is the charset's default where §3.3 gives one.
(define known-collations
  '(("utf8mb3" "utf8mb3_general_ci" "utf8mb3_bin" "utf8mb3_unicode_ci")
    ("latin1" "latin1_swedish_ci" "latin1_bin")
    ("utf8mb4" "utf8mb4_unicode_ci" "utf8mb4_0900_ai_ci" "utf8mb4_bin" "utf8mb4_general_ci")))
(define table-default-collation '(("utf8mb3" . "utf8mb3_general_ci") ("latin1" . "latin1_swedish_ci")))
(define (collation-charset coll)
  (or (for/first ([e known-collations] #:when (member coll (cdr e))) (car e))
      (cond [(member coll '("utf8mb4_0900_bin" "binary"))
             (fail "collation ~a is not modelled (NO PAD / binary; Critic C20)" coll)]
            [else (fail "unknown collation ~a" coll)])))
(define (check-charset cs)
  (cond [(assoc cs known-collations) cs]
        [(equal? cs "binary") (fail "charset binary is not modelled (Critic C20)")]
        [else (fail "unknown charset ~a" cs)]))

;; ------------------------------------------------------------------ types
(define int-bits '(("tinyint" . 8) ("smallint" . 16) ("mediumint" . 24) ("int" . 32) ("bigint" . 64)))
(define text-kinds '("tinytext" "text" "mediumtext" "longtext"))

(define (parse-enum-labels s)                    ; 'a','b''c' -> ("a" "b'c")
  (let loop ([cs (string->list s)] [acc '()])
    (cond
      [(null? cs) (reverse acc)]
      [(char=? (car cs) #\')
       (let lbl ([r (cdr cs)] [b '()])
         (cond [(null? r) (fail "unterminated enum label in ~s" s)]
               [(and (char=? (car r) #\') (pair? (cdr r)) (char=? (cadr r) #\')) (lbl (cddr r) (cons #\' b))]
               [(char=? (car r) #\')
                (define rest (cdr r))
                (cond [(null? rest) (loop '() (cons (list->string (reverse b)) acc))]
                      [(char=? (car rest) #\,) (loop (cdr rest) (cons (list->string (reverse b)) acc))]
                      [else (fail "bad enum label list ~s" s)])]
               [else (lbl (cdr r) (cons (car r) b))]))]
      [else (fail "bad enum label list ~s" s)])))

(define (parse-mysql-type str)
  (define s (string-downcase (string-trim str)))
  (define (num x) (string->number x))
  (cond
    [(regexp-match #px"^(tinyint|smallint|mediumint|int|bigint)(?:\\([0-9]+\\))?( unsigned)?$" s)
     => (lambda (m) (list 'int (cdr (assoc (cadr m) int-bits)) (and (caddr m) #t)))]
    [(regexp-match #px"^(varchar|char)\\(([0-9]+)\\)$" s)
     => (lambda (m) (list 'text (cadr m) (num (caddr m))))]
    [(member s text-kinds) (list 'text s #f)]
    [(regexp-match #px"^enum\\((.*)\\)$" (string-trim str))
     => (lambda (m) (let ([ls (parse-enum-labels (cadr m))])
                      (when (null? ls) (fail "empty enum ~s" str))
                      (list 'enum ls)))]
    [(regexp-match #px"^decimal\\(([0-9]+),([0-9]+)\\)( unsigned)?$" s)
     => (lambda (m) (list 'decimal (num (cadr m)) (num (caddr m)) (and (cadddr m) #t)))]
    [(regexp-match #px"^(double|float)(\\([0-9]+,[0-9]+\\))?$" s)
     => (lambda (m) (list 'float (if (equal? (cadr m) "double") 64 32) (caddr m)))]
    [(equal? s "date") '(date)]
    [(regexp-match #px"^(datetime|timestamp)(?:\\(([0-6])\\))?$" s)
     => (lambda (m) (list (string->symbol (cadr m)) (if (caddr m) (num (caddr m)) 0)))]
    [(equal? s "json") '(json)]
    [else (fail "unknown or unmodelled column type ~s" str)]))

(define (text-family? t) (and (memq (car t) '(text enum)) #t))

;; MySQL 8.0 information_schema.COLUMNS.COLUMN_TYPE spelling of a parsed type (display widths are
;; dropped since 8.0.19, except tinyint(1), which the parser keeps as plain tinyint: see below)
(define (column-type-string t raw)
  (case (car t)
    [(int) (string-append (car (findf (lambda (e) (= (cdr e) (cadr t))) int-bits))
                          (if (regexp-match? #px"^tinyint\\(1\\)" (string-downcase raw)) "(1)" "")
                          (if (caddr t) " unsigned" ""))]
    [(text) (if (caddr t) (format "~a(~a)" (cadr t) (caddr t)) (cadr t))]
    [(enum) (format "enum(~a)" (string-join (for/list ([l (cadr t)]) (format "'~a'" (string-replace l "'" "''"))) ","))]
    [(decimal) (format "decimal(~a,~a)~a" (cadr t) (caddr t) (if (cadddr t) " unsigned" ""))]
    [(float) (string-append (if (= (cadr t) 64) "double" "float") (or (caddr t) ""))]
    [(date) "date"]
    [(datetime timestamp) (if (zero? (cadr t)) (symbol->string (car t)) (format "~a(~a)" (car t) (cadr t)))]
    [(json) "json"]))

;; §3.3: (values charset collation) of a text-family column; #f #f otherwise
(define (resolve-collation type col-cs col-coll tbl-cs tbl-coll who)
  (cond
    [(not (text-family? type))
     (when (or col-cs col-coll) (fail "~a: a charset/collation on a non-text column" who))
     (values #f #f)]
    [col-coll
     (define cs (collation-charset col-coll))
     (when (and col-cs (not (equal? (check-charset col-cs) cs)))
       (fail "~a: collation ~a does not belong to charset ~a" who col-coll col-cs))
     (values cs col-coll)]
    [else
     (define cs (check-charset (or col-cs tbl-cs (fail "~a: no charset on the column or its table" who))))
     (cond
       [(and tbl-coll (equal? (collation-charset tbl-coll) cs)) (values cs tbl-coll)]
       [(assoc cs table-default-collation) => (lambda (e) (values cs (cdr e)))]
       [else (fail "~a: charset ~a with no stated collation (its default is server-dependent)" who cs)])]))

;; ------------------------------------------------------------------ import
(define (jstr x) (and (string? x) x))
(define (jlist j k) (let ([v (hash-ref j k '())]) (if (eq? v 'null) '() v)))   ; JSON null = none

(define (parse-fk raw who)
  (define m (regexp-match #px"FOREIGN KEY \\(([^)]*)\\) REFERENCES `([^`]+)` \\(([^)]*)\\)" raw))
  (unless m (fail "~a: unparsed foreign key ~s" who raw))
  (define (cols s) (for/list ([c (string-split s ",")]) (string-trim (string-trim c) "`")))
  (define od (regexp-match #px"ON DELETE (CASCADE|SET NULL|RESTRICT|NO ACTION|SET DEFAULT)" raw))
  (imp-fk #f (cols (cadr m)) (caddr m) (cols (cadddr m)) (and od (cadr od))))

(define (ident! x who)
  (unless (and (string? x) (regexp-match? #px"^[A-Za-z_][A-Za-z0-9_$]{0,63}$" x))
    (fail "~a: bad identifier ~s" who x))
  x)

(define (import-table db name j)
  (ident! name "table")
  (unless (hash? j) (fail "table ~a: not an object" name))
  (define tcs (jstr (hash-ref j 'charset #f)))
  (define tcoll (jstr (hash-ref j 'collation #f)))
  (when tcoll (collation-charset tcoll))
  (when tcs (check-charset tcs))
  (define cols
    (for/list ([c (hash-ref j 'columns (lambda () (fail "table ~a: no columns" name)))])
      (define cname (ident! (hash-ref c 'name #f) (format "table ~a: column" name)))
      (define who (format "~a.~a" name cname))
      (define raw (hash-ref c 'type))
      (define type (parse-mysql-type raw))
      (define nullable? (hash-ref c 'nullable))
      (unless (boolean? nullable?) (fail "~a: nullable must be a boolean" who))
      (define-values (cs coll) (resolve-collation type (jstr (hash-ref c 'charset #f)) (jstr (hash-ref c 'collation #f)) tcs tcoll who))
      (imp-col cname type nullable? cs coll (hash-ref c 'default #f) (eq? (hash-ref c 'auto_increment #f) #t))))
  (define names (map imp-col-name cols))
  (unless (= (length names) (length (remove-duplicates names))) (fail "table ~a: duplicate column" name))
  (define (known! cs) (for ([c cs]) (unless (member c names) (fail "table ~a: key names unknown column ~a" name c))) cs)
  (imp-table db name cols
             (known! (jlist j 'primary))
             (for/list ([u (jlist j 'unique)]) (cons (ident! (hash-ref u 'name #f) (format "table ~a: unique key" name)) (known! (hash-ref u 'cols))))
             (for/list ([f (jlist j 'fks)])
               (define k (parse-fk (hash-ref f 'raw) name))
               (known! (imp-fk-cols k))
               (for ([x (cons (imp-fk-ref-table k) (imp-fk-ref-cols k))]) (ident! x (format "table ~a: foreign key" name)))
               (struct-copy imp-fk k [name (ident! (hash-ref f 'name #f) (format "table ~a: foreign key" name))]))
             tcs tcoll))

(define (hex bs) (string-append* (for/list ([b bs]) (string-append (if (< b 16) "0" "") (number->string b 16)))))

;; bs: the schema file's bytes; sha: the declared sha256 (hex); db: "tenant" | "fg_config";
;; tables: #f (all) or a list of names, each of which must exist. Returns imp-tables in `tables` order
;; (all: file order).
(define (import-schema-bytes bs sha db tables)
  (define got (hex (sha256-bytes bs)))
  (unless (equal? got (string-downcase sha))
    (fail "schema sha256 ~a does not match the declared ~a" got sha))
  (unless (member db '("tenant" "fg_config")) (fail "unknown database ~a" db))
  (define j (with-input-from-bytes bs read-json))
  (define tj (and (hash? j) (hash-ref j 'tables #f)))
  (unless (hash? tj) (fail "schema has no tables object"))
  (define order (import-table-names bs))
  (unless (equal? (sort order string<?) (sort (map symbol->string (hash-keys tj)) string<?))
    (fail "table order scan disagrees with the parsed tables object"))
  (for/list ([n (or tables order)])
    (import-table db n (hash-ref tj (string->symbol n) (lambda () (fail "table ~a not in the schema" n))))))

(define (import-schema path sha db [tables #f])
  (import-schema-bytes (call-with-input-file path port->bytes) sha db tables))

;; table names in file order (read-json's hash is unordered)
(define (import-table-names bs)
  (define s (bytes->string/utf-8 bs))
  (define m (regexp-match-positions #px"\"tables\"\\s*:\\s*\\{" s))
  (unless m (fail "schema has no tables object"))
  (let loop ([i (cdar m)] [depth 0] [acc '()])
    (cond
      [(>= i (string-length s)) (reverse acc)]
      [else
       (define ch (string-ref s i))
       (cond
         [(char=? ch #\")
          (define e (let f ([k (add1 i)]) (cond [(char=? (string-ref s k) #\\) (f (+ k 2))] [(char=? (string-ref s k) #\") k] [else (f (add1 k))])))
          (define key (substring s (add1 i) e))
          (define after (regexp-match-positions #px"^\\s*:" s (add1 e)))
          (loop (add1 e) depth (if (and (= depth 0) after) (cons key acc) acc))]
         [(memv ch '(#\{ #\[)) (loop (add1 i) (add1 depth) acc)]
         [(memv ch '(#\} #\])) (if (= depth 0) (reverse acc) (loop (add1 i) (sub1 depth) acc))]
         [else (loop (add1 i) depth acc)])])))

;; ------------------------------------------------------------------ DSL facts
(define (int-range bits unsigned?)
  (if unsigned? (values 0 (sub1 (expt 2 bits))) (values (- (expt 2 (sub1 bits))) (sub1 (expt 2 (sub1 bits))))))

;; the DSL type of an imported column (DSL-KERNEL K2 spellings)
(define (col->dsl-type c)
  (define t (imp-col-type c))
  (case (car t)
    [(int) (if (= (cadr t) 24)
               (let-values ([(lo hi) (int-range 24 (caddr t))])
                 (list 'int 32 (if (caddr t) 'unsigned 'signed) (list 'min lo) (list 'max hi)))
               (list 'int (cadr t) (if (caddr t) 'unsigned 'signed)))]
    [(text)
     (define cs (string->symbol (imp-col-charset c))) (define co (string->symbol (imp-col-collation c)))
     (define kind (cadr t))
     (cond
       [(caddr t) (append (list 'text (list 'len (caddr t) 'char) cs co) (if (equal? kind "char") '(fixed) '()))]
       [else (list 'text (list 'len (case kind [("tinytext") 255] [("text") 65535] [("mediumtext") 16777215] [else 4294967295]) 'byte) cs co)])]
    [(enum) (cons 'enum (cons '(storage mysql-enum)
                              (for/list ([l (cadr t)] [i (in-naturals 1)]) (list (string->symbol (format "e~a" i)) l))))]
    [(decimal) (append (list 'decimal (cadr t) (caddr t)) (if (cadddr t) '(unsigned) '()))]
    [(float) (list 'float (cadr t))]
    [(date) '(date)]
    [(datetime timestamp) (list (car t) (list 'fsp (cadr t)))]
    [(json) '(json)]))

(define (g2s-columns-form tbl)
  (cons 'columns (for/list ([c (imp-table-cols tbl)])
                   (list (string->symbol (imp-col-name c)) (col->dsl-type c) (if (imp-col-nullable? c) 'null 'not-null)))))

;; ------------------------------------------------------------------ L4.2 judgments (DSL side)
;; P covers nullable column C iff P states NULL handling for C: (is-null C) or (not-null C) occurs in P.
(define (legacy-covers? p c)
  (let walk ([x p])
    (and (pair? x)
         (or (and (memq (car x) '(is-null not-null)) (pair? (cdr x)) (eq? (cadr x) c) (null? (cddr x)))
             (ormap walk x)))))

(define (fld k xs) (let ([e (assq k (filter pair? xs))]) (and e (cdr e))))

;; types: ((name def) ...). Returns the normal form: aliases and newtypes resolved, bool and i64 spelled.
(define (norm types t [seen '()])
  (cond
    [(eq? t 'bool) '(bool)]
    [(eq? t 'i64) '(int 64 signed)]
    [(symbol? t)
     (define d (assq t types))
     (cond [(not d) t]
           [(memq t seen) (fail "type ~a is defined in terms of itself" t)]
           [else (norm types (cadr d) (cons t seen))])]
    [(and (pair? t) (eq? (car t) 'newtype)) (norm types (cadr t) seen)]
    [else t]))

(define (int-bounds t)                           ; (int W s (min a) (max b)) -> (values lo hi)
  (define-values (lo hi) (int-range (cadr t) (eq? (caddr t) 'unsigned)))
  (define mn (fld 'min (cdddr t))) (define mx (fld 'max (cdddr t)))
  (values (if mn (max lo (car mn)) lo) (if mx (min hi (car mx)) hi)))
(define (enum-codes t) (for/list ([e (cdr t)] #:when (and (pair? e) (not (eq? (car e) 'storage)))) (cadr e)))
(define (enum-storage t) (let ([s (fld 'storage (cdr t))]) (and s (car s))))
(define (text-parts t)                           ; (text (len n u) cs coll mods...) -> values
  (define len (cadr t))
  (values (cadr len) (caddr len) (caddr t) (cadddr t) (and (memq 'fixed (cddddr t)) #t)
          (let ([d (fld 'domain (cddddr t))]) (or d '()))))
(define (bool-storage t)                         ; (bool) | (bool S ...) | (bool (storage S) ...) -> S | #f
  (cond [(fld 'storage (cdr t)) => car]
        [else (for/first ([x (cdr t)] #:when (symbol? x)) x)]))
(define (bool-class s) (if (eq? s 'yesno-enum) 'yesno (and (memq s '(#f tinyint01 tinyint-nonzero strict01)) 'int)))
(define (encodable? cs k)                        ; every char of k is in charset cs
  (andmap (lambda (ch) (case cs [(latin1) (<= (char->integer ch) #xFF)] [(utf8mb3) (<= (char->integer ch) #xFFFF)] [(utf8mb4) #t] [else #f]))
          (string->list k)))
(define (max-bytes cs) (case cs [(utf8mb4) 4] [(utf8mb3) 3] [(latin1) 1] [else #f]))

;; T' narrows T: every value of T' is a value of T, in T's storage family
(define (narrows? types t* t0)
  (define r (norm types t*)) (define c (norm types t0))
  (define (head x) (and (pair? x) (car x)))
  (cond
    [(equal? r c) #t]
    [(eq? (head c) 'int)
     (define-values (clo chi) (int-bounds c))
     (case (head r)
       [(int) (let-values ([(lo hi) (int-bounds r)]) (and (<= clo lo) (<= hi chi)))]
       [(enum) (and (eq? (enum-storage r) 'int)
                    (andmap (lambda (k) (and (exact-integer? k) (<= clo k chi))) (enum-codes r)))]
       ;; a bool stored as an int (no storage, tinyint01, tinyint-nonzero, strict01); never yesno-enum
       [(bool) (and (eq? (bool-class (bool-storage r)) 'int) (<= clo 0) (<= 1 chi))]
       [else #f])]
    [(eq? (head c) 'bool)                         ; a stated storage on the refine agrees with the column's
     (and (eq? (head r) 'bool) (or (not (bool-storage r)) (eq? (bool-class (bool-storage r)) (bool-class (bool-storage c)))))]
    ;; a json shape, or a decimal's wire spelling, refines the bare imported type
    [(eq? (head c) 'json) (and (eq? (head r) 'json) (equal? c '(json)))]
    [(eq? (head c) 'decimal)
     (and (eq? (head r) 'decimal) (>= (length r) 3) (>= (length c) 3) (equal? (take (cdr r) 2) (take (cdr c) 2))
          (eq? (and (memq 'unsigned (cdddr c)) #t) (and (memq 'unsigned (cdddr r)) #t)))]
    ;; a string-stored enum over a text column: every code a string that fits the column
    [(and (eq? (head c) 'text) (eq? (head r) 'enum) (eq? (enum-storage r) 'string))
     (let-values ([(cn cu ccs cco cfx cdom) (text-parts c)])
       (and (null? cdom)
            (andmap (lambda (k) (and (string? k) (encodable? ccs k)
                                     (not (and cfx (regexp-match? #px" $" k)))   ; CHAR strips trailing spaces on read
                                     (<= (if (eq? cu 'char) (string-length k) (bytes-length (string->bytes/utf-8 k))) cn)))
                    (enum-codes r))))]
    [(eq? (head c) 'text)
     (and (eq? (head r) 'text)
          (let-values ([(cn cu ccs cco cfx cdom) (text-parts c)] [(rn ru rcs rco rfx rdom) (text-parts r)])
            (and (eq? ccs rcs) (eq? cco rco) (eq? cfx rfx)
                 (andmap (lambda (d) (member d rdom)) cdom)
                 (cond [(eq? cu ru) (<= rn cn)]
                       [(and (eq? cu 'byte) (eq? ru 'char) (max-bytes rcs)) (<= (* rn (max-bytes rcs)) cn)]
                       [else #f]))))]
    [(and (eq? (head c) 'enum) (eq? (enum-storage c) 'mysql-enum))
     (case (head r)
       [(enum) (and (eq? (enum-storage r) 'mysql-enum)
                    (andmap (lambda (k) (and (member k (enum-codes c)) #t)) (enum-codes r)))]
       ;; a bool stored as a yes/no enum (DSL-KERNEL K2 bool storage yesno-enum)
       [(bool) (and (eq? (bool-storage r) 'yesno-enum) (member "Yes" (enum-codes c)) (member "No" (enum-codes c)) #t)]
       [else #f])]
    [else #f]))

;; One table's L4.2 verdicts. cols: ((c T null|not-null) ...); refs: ((c T' [(legacy id)]) ...);
;; preds: the predicates of the table's legacy forms. Returns ((widens c) | (unrefined c) ...), in
;; column order: a refine whose type (under option, if any) does not narrow the column type is
;; `widens`; a nullable column with no option refine and no legacy predicate covering it is `unrefined`.
(define (l42-judge types cols refs preds)
  (append*
   (for/list ([c cols])
     (define name (car c))
     (define r (assq name refs))
     (define rt (and r (pair? (cdr r)) (cadr r)))
     (define opt? (and (pair? rt) (eq? (car rt) 'option)))
     (append
      ;; (option T') admits NULL: on a NOT NULL column that alone widens
      (if (and rt (or (not (narrows? types (if opt? (cadr rt) rt) (cadr c)))
                      (and opt? (pair? (cddr c)) (eq? (caddr c) 'not-null))))
          (list (list 'widens name)) '())
      (if (and (pair? (cddr c)) (eq? (caddr c) 'null) (not opt?)
               (not (for/or ([p preds]) (legacy-covers? p name))))
          (list (list 'unrefined name))
          '())))))

;; ------------------------------------------------------------------ CLI
(module+ main
  (define args (vector->list (current-command-line-arguments)))
  (define (usage) (eprintf "usage: racket compiler/q-import.rkt [--g2s-columns] SCHEMA SHA256 DATABASE [TABLE ...]\n") (exit 2))
  (define g2s? (and (pair? args) (equal? (car args) "--g2s-columns")))
  (define as (if g2s? (cdr args) args))
  (unless (>= (length as) 3) (usage))
  (define ts (import-schema (car as) (cadr as) (caddr as) (if (null? (cdddr as)) #f (cdddr as))))
  (for ([t ts])
    (if g2s?
        (printf "(table ~a (db ~a)\n  ~s)\n" (imp-table-name t) (imp-table-database t) (g2s-columns-form t))
        (for ([c (imp-table-cols t)])
          (printf "~a\t~a\t~a\t~a\t~a\t~a\n" (imp-table-name t) (imp-col-name c)
                  (column-type-string (imp-col-type c) (format "~a" (imp-col-type c)))
                  (if (imp-col-nullable? c) "YES" "NO") (or (imp-col-charset c) "NULL") (or (imp-col-collation c) "NULL"))))))

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path fixture "test-fixtures/q-import-schema.json")
  (define fbs (call-with-input-file fixture port->bytes))
  (define fsha (hex (sha256-bytes fbs)))
  (define ts (import-schema fixture fsha "tenant"))
  (define (tb n) (findf (lambda (t) (equal? (imp-table-name t) n)) ts))
  (define (col t n) (findf (lambda (c) (equal? (imp-col-name c) n)) (imp-table-cols (tb t))))
  (check-equal? (map imp-table-name ts) (import-table-names fbs) "file order")
  ;; types and nullability
  (check-equal? (imp-col-type (col "issue" "id")) '(int 32 #f))
  (check-false (imp-col-nullable? (col "issue" "id")))
  (check-true (imp-col-nullable? (col "issue" "status")))
  (check-equal? (imp-col-type (col "issue" "status")) '(int 8 #f))
  (check-equal? (imp-col-type (col "issue" "name")) '(text "varchar" 127))
  (check-equal? (imp-col-type (col "issue" "lessons_learned")) '(enum ("Yes" "No")))
  (check-equal? (parse-mysql-type "enum('a''b','c')") '(enum ("a'b" "c")))
  (check-equal? (parse-mysql-type "bigint unsigned") '(int 64 #t))
  (check-equal? (parse-mysql-type "int(11)") '(int 32 #f))
  (check-equal? (parse-mysql-type "datetime(6)") '(datetime 6))
  (check-equal? (parse-mysql-type "double(8,2)") '(float 64 "(8,2)"))
  (check-equal? (column-type-string (parse-mysql-type "tinyint(1)") "tinyint(1)") "tinyint(1)")
  (check-equal? (column-type-string (parse-mysql-type "int(11)") "int(11)") "int")
  ;; §3.3 resolution
  (check-equal? (imp-col-collation (col "issue" "name")) "utf8mb3_general_ci" "table utf8mb3, null collations")
  (check-equal? (imp-col-collation (col "issue" "uuid")) "utf8mb4_unicode_ci" "column collation, null charset")
  (check-equal? (imp-col-charset (col "issue" "uuid")) "utf8mb4")
  (check-equal? (imp-col-collation (col "legacy_codes" "code")) "latin1_swedish_ci")
  (check-equal? (imp-col-collation (col "webhook_events" "url")) "utf8mb4_unicode_ci")
  (check-equal? (imp-col-collation (col "jobs" "output")) "utf8mb4_bin" "a _bin override in a utf8mb3 table")
  (check-false (imp-col-collation (col "issue" "id")) "non-text: no collation")
  ;; keys
  (check-equal? (imp-table-primary (tb "issue")) '("id"))
  (check-equal? (imp-fk-ref-table (car (imp-table-fks (tb "issue_followers")))) "issue")
  (check-equal? (imp-fk-cols (car (imp-table-fks (tb "issue_followers")))) '("issue_id"))
  ;; refusals
  (define (tbl1 col [tcs "utf8mb3"] [tcoll 'null])
    (string->bytes/utf-8
     (jsexpr->string (hasheq 'tables (hasheq 't (hasheq 'columns (list col) 'primary '() 'unique '() 'fks '()
                                                       'charset tcs 'collation tcoll))))))
  (define (c1 type [cs 'null] [coll 'null]) (hasheq 'name "x" 'type type 'nullable #f 'charset cs 'collation coll))
  (define (imp bs) (import-schema-bytes bs (hex (sha256-bytes bs)) "tenant" #f))
  (check-exn #rx"does not match" (lambda () (import-schema fixture (make-string 64 #\0) "tenant")))
  (check-exn #rx"not modelled" (lambda () (imp (tbl1 (c1 "varchar(10)" "utf8mb4" "utf8mb4_0900_bin")))))
  (check-exn #rx"not modelled" (lambda () (imp (tbl1 (c1 "varchar(10)" 'null "binary")))))
  (check-exn #rx"not modelled" (lambda () (imp (tbl1 (c1 "varchar(10)") "binary"))))
  (check-exn #rx"unknown collation" (lambda () (imp (tbl1 (c1 "varchar(10)" 'null "utf8mb4_ja_0900_as_cs")))))
  (check-exn #rx"unknown or unmodelled column type" (lambda () (imp (tbl1 (c1 "varbinary(16)")))))
  (check-exn #rx"unknown or unmodelled column type" (lambda () (imp (tbl1 (c1 "time")))))
  (check-exn #rx"server-dependent" (lambda () (imp (tbl1 (c1 "varchar(10)") "utf8mb4"))))
  (check-exn #rx"does not belong" (lambda () (imp (tbl1 (c1 "varchar(10)" "utf8mb3" "utf8mb4_bin")))))
  (check-exn #rx"not in the schema" (lambda () (import-schema fixture fsha "tenant" '("nope"))))
  (check-exn #rx"bad identifier" (lambda () (imp (tbl1 (hash-set (c1 "int") 'name "x` int); DROP")))))
  (check-exn #rx"bad identifier" (lambda () (imp (tbl1 (hash-set (c1 "int") 'name "a b")))))
  (check-exn #rx"bad identifier" (lambda () (let ([bs (string->bytes/utf-8 (jsexpr->string (hasheq 'tables (hasheq (string->symbol "t'1") (hasheq 'columns (list (c1 "int")) 'charset "utf8mb3" 'collation 'null)))))])
                                              (imp bs))))
  (check-not-exn (lambda () (imp (tbl1 (hash-set (c1 "int") 'name "_ok$1")))) "pass twin: a plain identifier")
  (check-exn #rx"order scan disagrees"
             (lambda () (let ([bs (string->bytes/utf-8 (string-append "{\"meta\": {\"tables\": {\"ghost\": 1}}, "
                                                                      (substring (bytes->string/utf-8 (tbl1 (c1 "int"))) 1)))])
                          (imp bs))))
  ;; DSL facts
  (check-equal? (col->dsl-type (col "issue" "name")) '(text (len 127 char) utf8mb3 utf8mb3_general_ci))
  (check-equal? (col->dsl-type (col "issue" "uuid")) '(text (len 36 char) utf8mb4 utf8mb4_unicode_ci fixed))
  (check-equal? (col->dsl-type (col "issue" "lessons_learned")) '(enum (storage mysql-enum) (e1 "Yes") (e2 "No")))
  (check-equal? (cadr (g2s-columns-form (tb "issue"))) '(id (int 32 signed) not-null))
  ;; L4.2: legacy coverage needs explicit NULL handling (DECIDE 2026-12-10d must-fail 1)
  (check-true (legacy-covers? '(or (is-null c) (= c "x")) 'c))
  (check-true (legacy-covers? '(not-null c) 'c))
  (check-false (legacy-covers? '(like-param-refined c) 'c) "mentions c, says nothing about NULL")
  (check-false (legacy-covers? '(in c (lits 1 2)) 'c))
  (check-false (legacy-covers? '(or (is-null d) (= c "x")) 'c) "NULL handling of another column")
  ;; L4.2: an (option T') refine narrows the column type (must-fail 2)
  (define types '((seq-num (int 32 signed)) (uid (newtype (int 32 signed (min 1)))) (t255 (text (len 255 char) utf8mb4 utf8mb4_bin))
                  (t10 (text (len 10 char) utf8mb4 utf8mb4_bin)) (t10u (text (len 10 char) utf8mb4 utf8mb4_unicode_ci))
                  (st (enum (storage int) (on 1) (off 0))) (wide (int 64 signed))))
  (check-true (narrows? types 'seq-num '(int 32 signed)) "alias of the column type")
  (check-true (narrows? types 'uid '(int 32 signed)) "a newtype with a min narrows")
  (check-true (narrows? types 't10 't255) "shorter text, same collation")
  (check-true (narrows? types 'st '(int 8 signed)) "int-coded enum inside the range")
  (check-true (narrows? types 't255 '(text (len 65535 byte) utf8mb4 utf8mb4_bin)))
  (check-false (narrows? types 't255 '(int 32 signed)) "text for an int column")
  (check-false (narrows? types 'wide '(int 32 signed)) "a wider int")
  (check-false (narrows? types 't255 't10) "longer text")
  (check-false (narrows? types 't10u 't10) "another collation")
  (check-false (narrows? types '(int 32 unsigned) '(int 32 signed)) "unsigned 32 exceeds signed 32")
  ;; the K2 spellings over the bare imported forms (pass twins), and their widenings (fail twins)
  (check-true (narrows? types '(json (shape t255)) '(json)) "a json shape")
  (check-false (narrows? types '(json (shape t255)) '(int 32 signed)))
  (check-true (narrows? types '(decimal 5 1 (wire decimal-number)) '(decimal 5 1)) "a decimal's wire spelling")
  (check-false (narrows? types '(decimal 6 1) '(decimal 5 1)) "a wider decimal")
  (check-false (narrows? types '(decimal 5 1) '(decimal 5 1 unsigned)) "a signed decimal over an unsigned column")
  (check-true (narrows? types '(enum (storage mysql-enum) (yes "Yes")) '(enum (storage mysql-enum) (e1 "Yes") (e2 "No"))))
  (check-false (narrows? types '(enum (storage mysql-enum) (maybe "Maybe")) '(enum (storage mysql-enum) (e1 "Yes") (e2 "No"))))
  (check-true (narrows? types '(bool (storage yesno-enum)) '(enum (storage mysql-enum) (e1 "Yes") (e2 "No"))))
  (check-false (narrows? types '(bool strict01) '(enum (storage mysql-enum) (e1 "Yes") (e2 "No"))))
  (check-false (narrows? types '(bool (storage yesno-enum)) '(enum (storage mysql-enum) (e1 "Active") (e2 "Inactive")))
               "yesno-enum over an enum without Yes/No labels")
  (check-false (narrows? types '(enum (storage mysql-enum) (x "x") (yesno-enum "y")) '(enum (storage mysql-enum) (e1 "Yes") (e2 "No")))
               "the word yesno-enum as a tag is not a storage")
  ;; a bool over an int column: int storages only (pass twins), never yesno-enum (fail twin)
  (check-true (narrows? types '(bool) '(int 8 signed)))
  (check-true (narrows? types '(bool tinyint01 (wire json-bool)) '(int 8 signed)))
  (check-true (narrows? types '(bool (storage tinyint-nonzero)) '(int 8 unsigned)))
  (check-false (narrows? types '(bool (storage yesno-enum)) '(int 8 signed)) "yes/no strings into an int column")
  (check-false (narrows? types '(bool yesno-enum) '(int 8 signed)))
  (check-true (narrows? types '(bool strict01) '(bool tinyint01)) "int storages agree")
  (check-false (narrows? types '(bool (storage yesno-enum)) '(bool tinyint01)) "a conflicting bool storage")
  (check-true (narrows? types '(enum (storage string) (a "copy") (b "reclassified")) '(text (len 20 char) utf8mb3 utf8mb3_general_ci)))
  (check-false (narrows? types '(enum (storage string) (a "a-much-longer-label")) '(text (len 5 char) utf8mb3 utf8mb3_general_ci)))
  (check-false (narrows? types '(enum (storage string) (a "x ")) '(text (len 5 char) latin1 latin1_swedish_ci fixed))
               "a trailing space does not round-trip through CHAR")
  (check-true (narrows? types '(enum (storage string) (a "x ")) '(text (len 5 char) latin1 latin1_swedish_ci)) "VARCHAR keeps it")
  (check-false (narrows? types '(enum (storage string) (a "\u0101")) '(text (len 5 char) latin1 latin1_swedish_ci)) "outside latin1")
  (check-true (narrows? types '(enum (storage string) (a "\u00e9")) '(text (len 5 char) latin1 latin1_swedish_ci)) "inside latin1")
  (check-false (narrows? types '(enum (storage string) (a "\U1F600")) '(text (len 5 char) utf8mb3 utf8mb3_general_ci)) "outside utf8mb3")
  (check-true (narrows? types '(float 64) '(float 64)))
  (check-false (narrows? types '(float 64) '(float 32)))
  (define cols '((id uid not-null) (a t255 null) (b t255 null) (c t255 null) (d (int 32 signed) null) (e seq-num null)))
  (check-equal? (l42-judge types cols
                           '((a (option t255)) (b t255) (d (option t255)) (e (option seq-num)))
                           '((or (is-null c) (= c "x"))))
                '((unrefined b) (widens d)))
  (check-equal? (l42-judge types cols '((a (option t255)) (d (option uid)) (e (option seq-num)))
                           '((like-param-refined b) (or (is-null c) (= c "x"))))
                '((unrefined b)) "a predicate mentioning b without NULL handling does not exempt b")
  ;; (option T') on a NOT NULL column admits NULL: widens; pass twin on a nullable column
  (check-equal? (l42-judge '() '((a (int 32 signed) not-null)) '((a (option (int 32 signed)))) '()) '((widens a)))
  (check-equal? (l42-judge '() '((a (int 32 signed) null)) '((a (option (int 32 signed)))) '()) '())
  (check-equal? (l42-judge '() '((a (int 32 signed) not-null)) '((a (int 32 signed))) '()) '() "a non-option refine of a NOT NULL column"))
