#lang racket/base
;; G2S declaration-instance generator (G2S-03; G2S-DESIGN §1.1 "Generated instances", §1.3, §2.4
;; item 2). tcb-report class: support.
;;
;; Reads a .g2s.shen module (a byte-level Shen S-expression reader; no Shen involved) and writes
;; the per-module instances of the closed kernel schemata that the Shen typing leg loads before the
;; module:
;;   <m>.props.gen.shen   loaded with (tc -): data the form macros need at read time
;;                        (T-RANGE literal bounds for k.fits?, table names, the canonical-S-IR heads)
;;   <m>.decl.gen.shen    loaded with (tc +): datatype instances only, one per declared name:
;;     T-RANGE guard (g2s-gen.rkt range-guard: literal, guard and canonical elimination rules),
;;     T-NEW (canonical elimination only: nominal), T-ENUM, T-TEXT/bool/date synonyms,
;;     table columns ((row T) and (row-nl T) field rules, insert value rules, insert result),
;;     query signatures and result fields (the option<->nl boundary: a nullable result field is
;;     bound as (expr (option T) nn)), qfn and defn/formatter signatures ([fsig f] : (fsig (A..) B),
;;     copied from the form's own signature), port ops and phase facts (K6: only for a ratified
;;     kind, with `delivery` where required; port-input only for readable kinds), http-errors, locks,
;;     tenant-params.
;;   G2S-03c: the column lists in the props file (bare columns in DML where/assign/touch), page-row
;;   column rules ((prow T): a nullable column is an option), page-query call facts ((qpage T), T the
;;   row table, instead of (qres Q)), and `cursor-ty` for a declared cursor type.
;; Generated files are never committed: the g2s check regenerates them per run (SG-1 is a mutant of
;; this module). Output is byte-stable: declaration order, no hashing of unordered structures.
;;
;; M1a provision: column facts come from a (columns (c T null|not-null) ...) field on the table
;; form until q-import (G2-19) emits them from the hash-pinned schema (K4: "imported, never authored").
;; G2-19: with SCHEMA-ROOT, a table form WITHOUT (columns ...) takes its columns from q-import: the
;; module's (database D (schema PATH (sha256 H))) is imported from SCHEMA-ROOT/PATH, refused unless
;; its sha256 is H, and the table's columns are q-import's DSL facts (g2s-columns-form). A table
;; form that states (columns ...) keeps them (the M1a provision; the synthetic modules in this
;; repository have no schema file, lane rule G2-DAG §0.8).
;;
;;   racket compiler/lang/g2s-decl.rkt MODULE OUT-DIR [SCHEMA-ROOT]
;;     -> OUT-DIR/<m>.props.gen.shen, <m>.decl.gen.shen
(require racket/list racket/string racket/file racket/port racket/path "g2s-table.rkt" "g2s-gen.rkt"
         (only-in "../q-import.rkt" import-schema imp-table-name g2s-columns-form l42-judge))
(provide read-shen-forms (struct-out bracket) module-decls props-text decl-text write-decls
         shen-type type-shen-name)

;; ---------------------------------------------------------------- Shen S-expression reader
(struct bracket (items) #:transparent)          ; [ ... ]

(define (read-shen-forms in)
  (define bs (if (bytes? in) in (port->bytes in)))
  (define n (bytes-length bs))
  (define i 0)
  (define (peek [k 0]) (if (< (+ i k) n) (bytes-ref bs (+ i k)) #f))
  (define (ws? b) (memv b '(32 9 10 13 12)))
  (define (delim? b) (or (not b) (ws? b) (memv b (map char->integer (string->list "()[]{}\"")))))
  (define (skip)
    (let loop ()
      (define b (peek))
      (cond
        [(not b) (void)]
        [(ws? b) (set! i (add1 i)) (loop)]
        [(and (eqv? b 92) (eqv? (peek 1) 92))            ; \\ line comment
         (let l () (when (and (peek) (not (eqv? (peek) 10))) (set! i (add1 i)) (l))) (loop)]
        [(and (eqv? b 92) (eqv? (peek 1) 42))            ; \* ... *\
         (set! i (+ i 2))
         (let l () (cond [(not (peek)) (error 'read-shen "unterminated block comment")]
                         [(and (eqv? (peek) 42) (eqv? (peek 1) 92)) (set! i (+ i 2))]
                         [else (set! i (add1 i)) (l)]))
         (loop)]
        [else (void)])))
  (define (read-item)
    (skip)
    (define b (peek))
    (cond
      [(not b) eof]
      [(eqv? b 40) (set! i (add1 i)) (read-seq 41)]
      [(eqv? b 91) (set! i (add1 i)) (bracket (read-seq 93))]
      [(memv b '(41 93)) (error 'read-shen "unexpected ~a at byte ~a" (integer->char b) i)]
      [(memv b '(123 125)) (set! i (add1 i)) (if (eqv? b 123) '|{| '|}|)]
      [(eqv? b 34)
       (set! i (add1 i))
       (define start i)
       (let l () (cond [(not (peek)) (error 'read-shen "unterminated string")]
                       [(eqv? (peek) 34) (void)]
                       [else (set! i (add1 i)) (l)]))
       (begin0 (bytes->string/utf-8 (subbytes bs start i)) (set! i (add1 i)))]
      [else
       (define start i)
       (let l () (unless (delim? (peek)) (set! i (add1 i)) (l)))
       (define tok (bytes->string/utf-8 (subbytes bs start i)))
       (if (regexp-match? #rx"^-?[0-9]+$" tok) (string->number tok) (string->symbol tok))]))
  (define (read-seq close)
    (let loop ([acc '()])
      (skip)
      (define b (peek))
      (cond
        [(not b) (error 'read-shen "unterminated list")]
        [(eqv? b close) (set! i (add1 i)) (reverse acc)]
        [else (loop (cons (read-item) acc))])))
  (let loop ([acc '()])
    (define f (read-item))
    (if (eof-object? f) (reverse acc) (loop (cons f acc)))))

;; ---------------------------------------------------------------- declarations
(define (field k fs) (let ([e (assq k (filter pair? fs))]) (and e (cdr e))))
(define (top-forms forms head) (filter (lambda (f) (and (pair? f) (eq? (car f) head))) forms))

;; Shen type text for a DSL type expression
(define (shen-type t)
  (cond
    [(eq? t 'bool) "boolean"]
    [(symbol? t) (symbol->string t)]
    [(and (pair? t) (eq? (car t) 'record))       ; (rcons f T (rcons ... rnil)): types never use [..]
     (let loop ([fs (cdr t)])
       (if (null? fs) "rnil" (format "(rcons ~a ~a ~a)" (caar fs) (shen-type (cadar fs)) (loop (cdr fs)))))]
    [(pair? t) (format "(~a)" (string-join (map shen-type t) " "))]
    [else (format "~a" t)]))
(define (type-shen-name t) (shen-type t))

(define (int-family? types t)
  (define d (and (symbol? t) (assq t types)))
  (or (eq? t 'i64) (and d (pair? (cadr d)) (eq? (car (cadr d)) 'int))))

;; (int W s (min a) (max b)) -> (values W s lo hi)
(define (int-spec def)
  (define w (cadr def)) (define s (caddr def))
  (define mn (field 'min (cdddr def))) (define mx (field 'max (cdddr def)))
  (values w s (and mn (car mn)) (and mx (car mx))))

(define (rule premises concl)
  (define p (string-join premises " "))
  (string-append (if (string=? p "") "" (string-append "  " p "\n"))
                 "  " (make-string (max 3 (string-length p) (string-length concl)) #\_) "\n"
                 "  " concl))
(define (datatype name rules) (string-append (format "(datatype ~a\n" name) (string-join rules "\n\n") ")\n"))
(define (fact term type) (rule '() (format "~a : ~a;" term type)))

(struct decls (types tables queries qfns fsigs ports errors locks tparams legacy) #:transparent)

;; imported: #f, or a procedure (db table) -> the table's (columns ...) form from q-import (G2-19).
;; With it, column facts are imported, never authored (K4): a table without (columns ...) takes the
;; imported form, and one that states (columns ...) must state exactly the imported facts. Without it
;; (no SCHEMA-ROOT) the M1a (columns ...) provision stands.
(define (module-decls forms #:imported [imported #f])
  (define types (for/list ([f (top-forms forms 'type)]) (list (cadr f) (caddr f))))
  (define (with-columns tb)
    (define stated (field 'columns (cddr tb)))
    (cond
      [(not imported) tb]
      [else
       (define imp (imported (car (or (field 'db (cddr tb)) '(tenant))) (cadr tb)))
       (cond
         [(not stated) (append tb (list imp))]
         [(equal? stated (cdr imp)) tb]
         [else
          (define diff (or (for/first ([a stated] [b (cdr imp)] #:unless (equal? a b)) (if (pair? a) (car a) a))
                           (let ([longer (if (> (length stated) (length (cdr imp))) stated (cdr imp))])
                             (car (list-ref longer (min (length stated) (length (cdr imp))))))))
          (error 'g2s-decl "table ~a: the stated (columns ...) differ from the imported schema facts at column ~a (column facts are imported, never authored: K4)"
                 (cadr tb) diff)])]))
  (decls types
         (map with-columns (top-forms forms 'table)) (top-forms forms 'query) (top-forms forms 'qfn)
         (append (top-forms forms 'defn) (top-forms forms 'formatter))
         (top-forms forms 'port) (top-forms forms 'http-error) (top-forms forms 'lock-decl)
         (top-forms forms 'tenant-param) (top-forms forms 'legacy)))

;; defn signature {A --> B --> C} as written: -> (values (A B) C)
(define (defn-sig f)
  (define toks (let loop ([xs (cddr f)] [in #f] [acc '()])
                 (cond [(null? xs) (reverse acc)]
                       [(eq? (car xs) '|{|) (loop (cdr xs) #t acc)]
                       [(eq? (car xs) '|}|) (reverse acc)]
                       [in (loop (cdr xs) #t (cons (car xs) acc))]
                       [else (loop (cdr xs) #f acc)])))
  (define parts (let loop ([xs toks] [cur '()] [acc '()])
                  (cond [(null? xs) (reverse (cons (reverse cur) acc))]
                        [(eq? (car xs) '-->) (loop (cdr xs) '() (cons (reverse cur) acc))]
                        [else (loop (cdr xs) (cons (car xs) cur) acc)])))
  (define ts (map (lambda (p) (if (= (length p) 1) (car p) p)) (filter pair? parts)))
  (values (drop-right ts 1) (last ts)))

(define (fsig-args+result f)
  (case (car f)
    [(defn) (defn-sig f)]
    [(formatter) (values (map cadr (caddr f)) (cadddr f))]))

(define (props-text t d)
  (define cs (table-canonical t))
  (define ctors (map row-head (filter row-ctor? (table-rows t))))
  (define (lst xs) (string-join (map symbol->string xs) " "))
  (string-append
   "\\* generated by compiler/lang/g2s-decl.rkt; do not edit *\\\n"
   (format "(set g2s.sir-flat [~a])\n" (lst (cdr (assq 'flat-nary cs))))
   (format "(set g2s.sir-lets [~a])\n" (lst (cdr (assq 'nested-let cs))))
   (format "(set g2s.sir-ctors [~a])\n" (lst ctors))
   (apply string-append
          (for/list ([ty (decls-types d)] #:when (and (pair? (cadr ty)) (eq? (car (cadr ty)) 'int)
                                                      (not (decl-problem t (decls-types d) (cadr ty)))))
            (define-values (w s lo hi) (int-spec (cadr ty)))
            (define g (range-guard t (symbol->string (car ty)) w s lo hi))
            (if (eq? g 'unknown)
                (format "(put ~a g2s.range unknown)\n" (car ty))
                (let-values ([(l h) (int-bounds t w s lo hi)])
                  (format "(put ~a g2s.range [~a ~a])\n" (car ty) l h)))))
   (apply string-append
          (for/list ([tb (decls-tables d)]) (format "(put ~a g2s.kind table)\n" (cadr tb))))
   ;; G2S-03c: the column names, for bare column references in DML where/assign/touch (forms.shen)
   (apply string-append
          (for/list ([tb (decls-tables d)])
            (format "(put ~a g2s.columns [~a])\n" (cadr tb)
                    (string-join (for/list ([c (or (field 'columns (cddr tb)) '())]) (symbol->string (car c))) " "))))))

(define (type-instances t d)
  (for/list ([ty (decls-types d)])
    (define name (symbol->string (car ty)))
    (define def (cadr ty))
    (define k (and (pair? def) (car def)))
    (define bad (decl-problem t (decls-types d) def))
    (if bad
     (format "\\\\ ~a: ill-formed declaration (~a): no Shen facts, so every use is a type error (kir-sig twin, G2S-03b)\n" name bad)
     (case k
      [(int)
       (define-values (w s lo hi) (int-spec def))
       (define g (range-guard t name w s lo hi))
       (string-append
        (if (eq? g 'unknown) (format "\\\\ ~a: a bound beyond +-(2^61-1): no Shen guard; its Shen leg is UNKNOWN\n" name) g)
        (datatype (string-append name "-facts")
                  (list (fact name "int-ty") (fact name "eqable") (fact name "ordable"))))]
      [(newtype)
       (define base (cadr def))
       (cond
         [(and (pair? base) (eq? (car base) 'int))
          (define-values (w s lo hi) (int-spec base))
          (define-values (l h) (int-bounds t w s lo hi))
          (define p (format "X : i64, (k.in? X ~a ~a) : verified >> P;" l h))
          (datatype name (list (rule (list p) (format "X : ~a >> P;" name))
                               (fact name "eqable") (fact name "ordable")))]
         [else (format "(synonyms ~a ~a)\n" name (shen-type (if (pair? base) (type-def->shen base) base)))])]
      [(enum enum-open)
       (define storage (field 'storage (cdr def)))
       (define tags (for/list ([c (cdr def)] #:when (and (pair? c) (not (eq? (car c) 'storage)))) (car c)))
       (define tags* (if (eq? k 'enum-open) (filter symbol? (cdr def)) tags))
       (datatype name
                 (append
                  (list (rule (list (format "if (element? Tag [~a])" (string-join (map symbol->string tags*) " ")))
                              (format "[enum ~a Tag] : (expr ~a nn);" name name))
                        (fact name "eqable"))
                  (if (and storage (eq? (car storage) 'mysql-enum)) '() (list (fact name "ordable")))))]
      [(text bool date datetime timestamp instant)
       (format "(synonyms ~a ~a)\n" name (type-def->shen def))]
      ;; G2S-03c: a declared keyset cursor type is opaque; it may be a keyset's (cursor C) parameter
      [(cursor) (datatype (string-append name "-facts") (list (fact name "cursor-ty")))]
      [else (format "\\\\ ~a: no Shen schema (Racket-only)\n" name)]))))

;; G2S-03b stage b-kir: kir-sig's type-table judgments (compiler/kir-sig.rkt check-type, int-range,
;; enum-codes) on the DSL spelling of an int, newtype, enum or enum-open declaration. -> #f, or the
;; reason the declaration is ill-formed. An ill-formed declaration gets no Shen facts, so every use
;; of it is a type error (the EM-08 pattern); kir-sig rejects the same declaration in its types
;; table. The KX-full suite kir (g2s-kx.rkt) compares the two verdicts on twinned cases.
(define (decl-problem t types def [seen '()])
  (define k (and (pair? def) (car def)))
  (case k
    [(int) (int-problem t def)]
    [(newtype)
     (define base (and (pair? (cdr def)) (null? (cddr def)) (cadr def)))
     (cond
       [(and (pair? base) (eq? (car base) 'int)) (int-problem t base)]
       [(and (symbol? base) (memq base seen)) "newtype: cyclic base"]
       [(and (symbol? base) (assq base types))
        => (lambda (e) (define b (cadr e))
             (if (and (pair? b) (memq (car b) '(int newtype)))
                 (decl-problem t types b (cons base seen))
                 "newtype must be of an int type"))]
       [else "newtype must be of an int type"])]
    [(enum) (enum-problem (cdr def))]
    [(enum-open)
     (define xs (cdr def))
     (cond [(null? xs) "enum-open is empty"]
           [(not (andmap symbol? xs)) "enum-open takes tag symbols only"]
           [(check-duplicates xs) "duplicate enum-open tag"]
           [else #f])]
    [else #f]))

;; kir-sig int-range: width in the table's int-widths, signed|unsigned, then (bounds) min <= max,
;; then the width range contains min..max (unsigned 64 stops at the unsigned cap, 2^63-1)
(define (int-problem t def)
  (define w (and (pair? (cdr def)) (cadr def)))
  (define s (and (pair? (cdr def)) (pair? (cddr def)) (caddr def)))
  (define opts (if (and w s) (cdddr def) '()))
  (cond
    [(not (and (memv w (kernel-ref t 'int-widths)) (memq s '(signed unsigned))))
     "int needs a width in the table's int-widths and signed|unsigned"]
    [(not (and (andmap (lambda (o) (and (pair? o) (memq (car o) '(min max)) (pair? (cdr o))
                                        (null? (cddr o)) (exact-integer? (cadr o)))) opts)
               (not (check-duplicates (map car opts)))))
     "int takes at most one (min N) and one (max N)"]
    [else
     (define wlo (if (eq? s 'signed) (- (expt 2 (sub1 w))) 0))
     (define whi (if (eq? s 'signed) (sub1 (expt 2 (sub1 w))) (min (sub1 (expt 2 w)) (car (kernel-ref t 'unsigned-cap)))))
     (define lo (let ([m (field 'min opts)]) (if m (car m) wlo)))
     (define hi (let ([m (field 'max opts)]) (if m (car m) whi)))
     (cond [(> lo hi) "int min > max"]
           [(not (<= wlo lo hi whi)) "int min/max leave the width range"]
           [else #f])]))

;; kir-sig enum-codes on (enum (storage S) (tag [code] [(wire "w")]) ...): S is int, string or
;; mysql-enum; every entry has a wire or none does; an int store is an int64, a string store a
;; string; a mysql-enum member may omit its store (the tag's spelling) and is never "" or ends in a
;; space; tags, stores and wires are each unique
(define (enum-problem cs)
  (define st (field 'storage cs))
  (define storage (and st (pair? st) (null? (cdr st)) (car st)))
  (define es (filter (lambda (c) (not (and (pair? c) (eq? (car c) 'storage)))) cs))
  (define (wire-of e) (let ([w (filter (lambda (x) (and (pair? x) (eq? (car x) 'wire))) (cdr e))]) (and (pair? w) (car w))))
  (define (store-of e) (let ([xs (filter (lambda (x) (not (and (pair? x) (eq? (car x) 'wire)))) (cdr e))])
                         (cond [(null? xs) (and (eq? storage 'mysql-enum) (symbol->string (car e)))]
                               [(null? (cdr xs)) (car xs)]
                               [else 'bad])))
  (define (int64? x) (and (exact-integer? x) (<= (- (expt 2 63)) x (sub1 (expt 2 63)))))
  (cond
    [(not (and (memq storage '(int string mysql-enum)) (= (length (filter (lambda (c) (and (pair? c) (eq? (car c) 'storage))) cs)) 1)
               (pair? es) (andmap (lambda (e) (and (pair? e) (symbol? (car e)))) es)
               (let ([ws (map (lambda (e) (and (wire-of e) #t)) es)]) (or (andmap values ws) (not (ormap values ws))))))
     "enum needs (storage int|string|mysql-enum) and uniform (tag store [(wire w)]) entries"]
    [(not (andmap (lambda (e)
                    (define v (store-of e)) (define w (wire-of e))
                    (and (if (eq? storage 'int) (int64? v)
                             (and (string? v) (not (and (eq? storage 'mysql-enum) (regexp-match? #px"^$| $" v)))))
                         (or (not w) (and (= (length w) 2) (string? (cadr w))))))
                  es))
     "enum has a bad store or wire spelling"]
    [(check-duplicates (map car es)) "duplicate enum tag"]
    [(check-duplicates (map store-of es)) "duplicate enum store"]
    [(check-duplicates (filter values (map (lambda (e) (let ([w (wire-of e)]) (and w (cadr w)))) es))) "duplicate enum wire"]
    [else #f]))

(define (type-def->shen def)
  (case (car def)
    [(text) (format "(text ~a)" (list-ref def 3))]
    [(bool) "boolean"]
    [(date) "date"]
    [(datetime timestamp) "datetime"]
    [(instant) "instant"]
    [else (shen-type def)]))

;; columns: (c T null|not-null); refine (c T') narrows; (option T') on a nullable column
(define (table-instances d)
  (for/list ([tb (decls-tables d)])
    (define name (symbol->string (cadr tb)))
    (define db (car (or (field 'db (cddr tb)) '(tenant))))
    (define cols (or (field 'columns (cddr tb)) '()))
    (define refs (or (field 'refine (cddr tb)) '()))
    (define (eff c)
      (define r (assq (car c) refs))
      (define nullable (eq? (caddr c) 'null))
      (define rt (and r (cadr r)))
      (define base (cond [(and rt (pair? rt) (eq? (car rt) 'option)) (cadr rt)] [rt rt] [else (cadr c)]))
      (values base nullable))
    (define rules
      (append
       (list (fact name (format "(table ~a)" db)))
       (append*
        (for/list ([c cols])
          (define-values (ty nl) (eff c))
          (define st (shen-type ty))
          (define int? (int-family? (decls-types d) ty))
          (list
           (rule (list (format "X : (row ~a);" name)) (format "[dot X ~a] : (expr ~a ~a);" (car c) st (if nl "nl" "nn")))
           (rule (list (format "X : (row-nl ~a);" name)) (format "[dot X ~a] : (expr ~a nl);" (car c) st))
           ;; G2S-03c: a page row (map's binder) crosses the option<->nl boundary at the binding
           (rule (list (format "X : (prow ~a);" name)) (format "[dot X ~a] : (expr ~a nn);" (car c) (if nl (format "(option ~a)" st) st)))
           (rule (list (cond [(and int? nl) "E : (expr (option T2) nn); T2 : int-ty;"]
                             [int? "E : (expr T2 nn); T2 : int-ty;"]
                             [nl (format "E : (expr (option ~a) nn);" st)]
                             [else (format "E : (expr ~a nn);" st)])
                       (format "Vs : (ivals ~a);" name))
                 (format "[[~a E] | Vs] : (ivals ~a);" (car c) name)))))
       (list (fact "[]" (format "(ivals ~a)" name))
             (rule (list (format "X : (ins-res ~a);" name))
                   (format "[dot X last-id] : (expr ~a nn);"
                           (let ([id (assq 'id cols)]) (if id (let-values ([(ty _n) (eff id)]) (shen-type ty)) "i64"))))
             (rule (list (format "X : (ins-res ~a);" name)) "[dot X affected] : (expr i64 nn);"))))
    (datatype (string-append "g2s-table-" name) rules)))

;; L§4.2 (G2S-11; tightened by G2-19 to K4's q-import rule): "a nullable column must be refined to an
;; option or covered by a legacy predicate", and a refinement only narrows. The judgments are
;; q-import's l42-judge (compiler/q-import.rkt, checked). A violation becomes a definition whose body
;; cannot have its declared type, so the module's typing leg REJECTs with the definition naming table
;; and column, whether or not the column is used:
;;   g2s.nullable-unrefined.T.C  a nullable C with no (option T') refine and no legacy predicate on T
;;                               that states NULL handling for C ((is-null C) or (not-null C)); a
;;                               predicate that only mentions C no longer exempts it (the M1a
;;                               approximation, G2S-LANGUAGE D8, is retired: DECIDE 2026-12-10d, 1);
;;   g2s.refine-widens.T.C       a refine of C whose type (under option, if any) does not narrow C's
;;                               column type (DECIDE 2026-12-10d, 2: an (option T') with T' not C's
;;                               type or a narrowing of it).
(define (nullable-unrefined d)
  (append*
   (for/list ([tb (decls-tables d)])
     (define cols (or (field 'columns (cddr tb)) '()))
     (define refs (or (field 'refine (cddr tb)) '()))
     (define preds (for/list ([l (decls-legacy d)] #:when (and (pair? (cddr l)) (eq? (caddr l) (cadr tb)) (pair? (cdddr l))))
                     (cadddr l)))
     (for/list ([v (l42-judge (decls-types d) cols refs preds)])
       (if (eq? (car v) 'unrefined)
           (format "\\\\ L4.2: ~a.~a is nullable but neither refined to (option T) nor covered by a legacy predicate stating its NULL handling\n(define g2s.nullable-unrefined.~a.~a {--> l4.2-nullable-column-needs-option-refine} -> unrefined)\n"
                   (cadr tb) (cadr v) (cadr tb) (cadr v))
           (format "\\\\ L4.2/K4: the refine of ~a.~a does not narrow the column type\n(define g2s.refine-widens.~a.~a {--> k4-refine-must-narrow-the-column-type} -> widens)\n"
                   (cadr tb) (cadr v) (cadr tb) (cadr v)))))))

(define (vars n) (for/list ([i (in-range 1 (add1 n))]) (format "A~a" i)))

(define (query-instances d)
  (for/list ([q (decls-queries d)])
    (define name (symbol->string (cadr q)))
    (define ps (or (field 'params (cddr q)) '()))
    (define res (let ([r (field 'result (cddr q))]) (if (and r (pair? (car r)) (eq? (caar r) 'record)) (cdar r) '())))
    (define vs (vars (length ps)))
    (define call (format "[qcall ~a~a]" name (string-append* (map (lambda (v) (string-append " " v)) vs))))
    (define arg-premises (for/list ([p ps] [v vs]) (format "~a : (expr ~a nn);" v (shen-type (cadr p)))))
    (cond
      ;; G2S-03c: a page query (result (page ...)) is called only by read-page: (qpage T), T its row
      ;; table; no (qres Q), so read-one cannot read it. No row table, no facts (read-page rejects)
      [(page-query? q)
       (define tb (page-row-table q))
       (if tb
           (datatype (string-append "g2s-q-" name) (list (rule arg-premises (format "~a : (qpage ~a);" call tb))))
           (format "\\\\ query ~a: a page whose rows are not one table's (no single unselected `from`, or a (page (row T)) naming another table): no facts\n" name))]
      [else (query-facts name call arg-premises res)])))

;; (result (page X)): a page query
(define (page-query? q)
  (let ([r (field 'result (cddr q))]) (and r (pair? (car r)) (eq? (caar r) 'page))))
;; its row table: the one table F of a body with a single `from` and no select/group/join/left-join/
;; distinct (its rows are F's rows). A (page (row T)) result must name that table: T = F, else #f, so
;; no facts and read-page REJECTs (DECIDE 2026-12-10b, page row table; KX page-rowtable-fail).
(define (page-row-table q)
  (define x (cadr (car (field 'result (cddr q)))))
  (define body (let ([b (field 'body (cddr q))]) (and b (car b))))
  (define (walk t) (cond [(and (pair? t) (eq? (car t) 'from) (pair? (cdr t))) (list (cadr t))]
                         [(list? t) (append-map walk t)] [else '()]))
  (define (heads t) (cond [(and (list? t) (pair? t)) (append (if (symbol? (car t)) (list (car t)) '()) (append-map heads t))] [else '()]))
  (define fs (remove-duplicates (walk body)))
  (define f (and (= (length fs) 1) (null? (filter (lambda (h) (memq h '(select group join left-join distinct))) (heads body)))
                 (car fs)))
  (cond [(and (pair? x) (eq? (car x) 'row) (pair? (cdr x))) (and f (eq? (cadr x) f) f)]
        [else f]))

(define (query-facts name call arg-premises res)
    (datatype (string-append "g2s-q-" name)
              (cons (rule arg-premises (format "~a : (qres ~a);" call name))
                    (for/list ([f res])
                      (define ty (if (eq? (caddr f) 'nullable) (format "(option ~a)" (shen-type (strip-option (cadr f)))) (shen-type (cadr f))))
                      (rule (list (format "X : (res ~a);" name)) (format "[dot X ~a] : (expr ~a nn);" (car f) ty))))))
(define (strip-option t) (if (and (pair? t) (eq? (car t) 'option)) (cadr t) t))

(define (qfn-instances d)
  (for/list ([q (decls-qfns d)])
    (define name (symbol->string (cadr q)))
    (define ps (caddr q))
    (define vs (vars (length ps)))
    (define tables (map (lambda (tb) (cadr tb)) (decls-tables d)))
    (datatype (string-append "g2s-qfn-" name)
              (list (rule (for/list ([p ps] [v vs])
                            (if (memq (cadr p) tables) (format "~a : (row ~a);" v (cadr p)) (format "~a : (expr ~a nn);" v (shen-type (cadr p)))))
                          (format "[qfn-call ~a~a] : (pred nl);" name (string-append* (map (lambda (v) (string-append " " v)) vs))))))))

;; one signature instance per defn/formatter, copied from its own signature (SG-1)
(define (fsig-instances d)
  (for/list ([f (decls-fsigs d)])
    (define-values (args res) (fsig-args+result f))
    (datatype (format "g2s-fsig-~a" (cadr f))
              (list (fact (format "[fsig ~a]" (cadr f))
                          (format "(fsig (~a) ~a)" (string-join (map shen-type args) " ") (shen-type res)))))))

(define (port-instances t d)
  ;; K6 (Shen side): the kind must be a ratified port-kind row of the construct table; append,
  ;; enqueue, http-out and consume-decide need (delivery at-most-once|at-least-once|best-effort).
  ;; A port failing either gets no facts at all, so every use of it is a type error (EM-08). Only
  ;; kinds whose result may be eliminated get `P : port-input`, the premise of every let-port rule:
  ;; an append/enqueue result never reaches a guard or response (EM-03), and a consume-decide port
  ;; has no input-word rule (EM-09; it is reached only through a Port Req/Resp statement, design C).
  (define kinds (for/list ([r (table-rows t)] #:when (eq? (row-ctx r) 'port-kind)) (row-head r)))
  (for/list ([p (decls-ports d)])
    (define name (symbol->string (cadr p)))
    (define fs (cddr p))
    (define kind (let ([k (field 'kind fs)]) (and k (pair? k) (car k))))
    (define delivery (let ([v (field 'delivery fs)]) (and v (pair? v) (car v))))
    (define phases (or (field 'phase fs) '()))
    (define legacy (or (field 'legacy-phase fs) '()))
    (define dry (or (field 'dry-run fs) '()))
    (define ops (filter (lambda (x) (and (pair? x) (eq? (car x) 'op))) fs))
    (cond
      [(not (memq kind kinds))
       (format "\\\\ port ~a: kind ~a is not a ratified port-kind (K6): no facts\n" name kind)]
      [(and (memq kind '(append enqueue http-out consume-decide))
            (not (memq delivery '(at-most-once at-least-once best-effort))))
       (format "\\\\ port ~a: kind ~a without (delivery at-most-once|at-least-once|best-effort) (K6, EM-08): no facts\n" name kind)]
      [else
       (datatype (string-append "g2s-port-" name)
                 (append
                  (for/list ([o ops])
                    (define in (car (or (field 'in (cddr o)) '(unit))))
                    (define out (car (or (field 'out (cddr o)) '(unit))))
                    (rule (list (format "A : (expr ~a nn);" (shen-type in)))
                          (format "[pcall ~a ~a A] : (pres ~a);" name (cadr o) (shen-type out))))
                  (if (memq kind '(append enqueue consume-decide)) '() (list (fact name "port-input")))
                  (if (memq 'pre-tx phases) (list (fact name "(port-phase out)")) '())
                  (if (memq 'in-tx phases) (list (fact name "(port-phase in)")) '())
                  (if (memq 'post-commit phases) (list (fact name "port-post-commit")) '())
                  (if (memq 'in-tx legacy) (list (fact name "port-legacy-in-tx")) '())
                  (if (memq 'suppress dry) (list (fact name "port-dry-suppress")) '())))])))

(define (simple-facts xs type prefix)
  (if (null? xs) '()
      (list (datatype prefix (for/list ([x xs]) (fact (cadr x) type))))))

(define (decl-text t d)
  (string-append
   "\\* generated by compiler/lang/g2s-decl.rkt; do not edit *\\\n\n"
   (string-join
    (append (type-instances t d) (table-instances d) (nullable-unrefined d) (query-instances d) (qfn-instances d)
            (fsig-instances d) (port-instances t d)
            (simple-facts (decls-errors d) "http-err" "g2s-http-errors")
            (simple-facts (decls-locks d) "lock-name" "g2s-locks")
            (simple-facts (decls-tparams d) "tenant-param" "g2s-tenant-params"))
    "\n")))

(define (write-decls t module-path dir #:schema-root [root #f])
  (define forms (call-with-input-file module-path read-shen-forms))
  (define d (module-decls forms #:imported (and root (schema-columns forms root))))
  (define base (regexp-replace #rx"[.]g2s[.]shen$|[.]kx[.]shen$|[.]shen$" (path->string (file-name-from-path module-path)) ""))
  (make-directory* dir)
  (define pp (build-path dir (string-append base ".props.gen.shen")))
  (define dp (build-path dir (string-append base ".decl.gen.shen")))
  (call-with-output-file pp #:exists 'truncate (lambda (o) (write-string (props-text t d) o)))
  (call-with-output-file dp #:exists 'truncate (lambda (o) (write-string (decl-text t d) o)))
  (values pp dp))

;; G2-19: (db table) -> the (columns ...) form q-import gives for the table, from the module's
;; (database D (schema PATH (sha256 H))) forms resolved under root; an unknown database or table is an error
(define (schema-columns forms root)
  (define dbs (for/list ([f (top-forms forms 'database)])
                (define sc (field 'schema (cddr f)))
                (unless (and sc (string? (car sc)) (field 'sha256 (cdr sc)))
                  (error 'g2s-decl "database ~a: expected (schema PATH (sha256 H))" (cadr f)))
                (unless (and (relative-path? (car sc)) (not (memq 'up (explode-path (car sc)))))
                  (error 'g2s-decl "database ~a: schema path ~s must stay under SCHEMA-ROOT (relative, no ..)" (cadr f) (car sc)))
                (list (cadr f) (build-path root (car sc)) (car (field 'sha256 (cdr sc))))))
  (lambda (db table)
    (define e (or (assq db dbs) (error 'g2s-decl "table ~a: no (database ~a ...) form" table db)))
    ;; the DSL spells the second database fg-config (or fg_config); its schema tag is fg_config (D§3.9)
    (define tag (if (memq db '(fg-config fg_config)) "fg_config" (symbol->string db)))
    (g2s-columns-form (car (import-schema (cadr e) (caddr e) tag (list (symbol->string table)))))))

(module+ main
  (define args (current-command-line-arguments))
  (unless (<= 2 (vector-length args) 3)
    (eprintf "usage: racket compiler/lang/g2s-decl.rkt MODULE OUT-DIR [SCHEMA-ROOT]\n") (exit 2))
  (let-values ([(pp dp) (write-decls (read-table) (vector-ref args 0) (vector-ref args 1)
                                     #:schema-root (and (= (vector-length args) 3) (vector-ref args 2)))])
    (void)))

(module+ test
  (require rackunit)
  (define t (read-table))
  ;; reader: comments, strings, brackets, numeric tokens, braces as symbols
  (check-equal? (read-shen-forms #"\\\\ c\n(a \"x y\" -7 [some X] { A --> B }) \\* b *\\ (c)")
                (list (list 'a "x y" -7 (bracket '(some X)) '|{| 'A '--> 'B '|}|) '(c)))
  (check-equal? (read-shen-forms #"(t \"\xc3\xa9\")") (list (list 't "é")))
  (check-exn exn:fail? (lambda () (read-shen-forms #"(a")))
  ;; a small module
  (define src #"(type seq-num (int 32 signed))
(type uid (newtype (int 32 signed (min 1))))
(type st (enum (storage int) (on 1) (off 0)))
(type t255 (text (len 255 char) utf8mb4 utf8mb4_bin))
(table issue (db tenant) (columns (id uid not-null) (seq_num (int 32 signed) not-null) (pseq (int 32 signed) null) (name t255 null))
  (refine (seq_num seq-num) (pseq (option seq-num))))
(query q1 (db tenant) (params (p uid)) (body (from issue i)) (result (record (m (option seq-num) nullable) (c t255 always))) (cardinality one))
(defn next {(option seq-num) --> i64} [none] -> 1 [some M] -> (add M 1))
(formatter nm ((code t255) (seq i64)) t255 (concat code \"-\") (max-chars 31))
(port ev (kind enqueue) (delivery best-effort) (op created (in (record (issue-id uid))) (out unit)) (phase post-commit) (legacy-phase in-tx) (dry-run suppress))
(port rd (kind control-read) (op get (in uid) (out bool)) (phase pre-tx))
(port nodel (kind enqueue) (op created (in uid) (out unit)) (phase post-commit))
(port badkind (kind call) (op get (in uid) (out bool)) (phase pre-tx))
(port dec (kind consume-decide) (delivery at-least-once) (op decide (in uid) (out bool)) (phase pre-tx))
(http-error lock-busy (status 422))")
  (define d (module-decls (read-shen-forms src)))
  (define txt (decl-text t d))
  (define (has s) (check-true (string-contains? txt s) s))
  (has "(k.in? X -2147483648 2147483647) : verified")
  (has "if (k.lit-in? X -2147483648 2147483647)")
  (has "X : uid >> P;")
  (check-false (string-contains? txt "X : uid;") "T-NEW has no introduction rule (nominal)")
  (has "if (element? Tag [on off])")
  (has "(synonyms t255 (text utf8mb4_bin))")
  (has "issue : (table tenant);")
  (has "[dot X seq_num] : (expr seq-num nn);")
  (has "[dot X pseq] : (expr seq-num nl);")
  (has "[dot X name] : (expr t255 nl);")
  (has "[dot X pseq] : (expr seq-num nl);")
  (has "E : (expr (option T2) nn); T2 : int-ty; Vs : (ivals issue);")
  (has "[dot X last-id] : (expr uid nn);")
  (has "A1 : (expr uid nn);")
  (has "[qcall q1 A1] : (qres q1);")
  (has "[dot X m] : (expr (option seq-num) nn);")
  (has "[dot X c] : (expr t255 nn);")
  (has "[fsig next] : (fsig ((option seq-num)) i64);")
  (has "[fsig nm] : (fsig (t255 i64) t255);")
  (has "A : (expr (rcons issue-id uid rnil) nn);")
  (has "[pcall ev created A] : (pres unit);")
  (has "ev : port-post-commit;")
  (has "ev : port-legacy-in-tx;")
  (has "ev : port-dry-suppress;")
  (has "lock-busy : http-err;")
  ;; K6: readable kinds only get port-input; no delivery or an unratified kind gives no facts
  (has "rd : port-input;")
  (has "rd : (port-phase out);")
  (check-false (string-contains? txt "ev : port-input;") "an enqueue result has no elimination (EM-03)")
  (check-false (string-contains? txt "dec : port-input;") "consume-decide has no input-word rule (EM-09)")
  (has "[pcall dec decide A] : (pres boolean);")
  (check-false (string-contains? txt "[pcall nodel") "enqueue without delivery: no facts (EM-08)")
  (check-false (string-contains? txt "nodel :") "enqueue without delivery: no facts (EM-08)")
  (has "port nodel: kind enqueue without (delivery")
  (check-false (string-contains? txt "[pcall badkind") "an unratified kind: no facts")
  (has "port badkind: kind call is not a ratified port-kind")
  ;; L§4.2 (G2S-11): an unrefined nullable column gets an ill-typed definition; refined or
  ;; legacy-covered columns get none
  (has "(define g2s.nullable-unrefined.issue.name {--> l4.2-nullable-column-needs-option-refine} -> unrefined)")
  (check-false (string-contains? txt "g2s.nullable-unrefined.issue.pseq") "refined to (option seq-num)")
  (check-false (string-contains? txt "g2s.nullable-unrefined.issue.seq_num") "not nullable")
  (let ([txt2 (decl-text t (module-decls (read-shen-forms
                                           #"(table tg (db tenant) (columns (id uid not-null) (a t255 null) (b t255 null) (c t255 null))
  (refine (a (option t255)) (b t255)))
(legacy lr-c tg (or (is-null c) (= c \"x\")) refuse (why \"w\"))")))])
    (check-false (string-contains? txt2 "g2s.nullable-unrefined.tg.a") "option refine")
    (check-true (string-contains? txt2 "g2s.nullable-unrefined.tg.b") "a non-option refine of a nullable column")
    (check-false (string-contains? txt2 "g2s.nullable-unrefined.tg.c") "covered by a legacy predicate"))
  ;; G2-19 (DECIDE orchestrator note 2026-12-10d), must-fail 1: a legacy predicate that mentions C
  ;; without stating its NULL handling does not exempt C; pass twin: one that does
  (define (decl-of src) (decl-text t (module-decls (read-shen-forms src))))
  (define tg-cols #"(type t255 (text (len 255 char) utf8mb4 utf8mb4_bin))
(type uid (newtype (int 32 signed (min 1))))
(table tg (db tenant) (columns (id uid not-null) (c t255 null) (k (int 32 signed) null))\n")
  (let ([fail (decl-of (bytes-append tg-cols #"  (refine (k (option uid))))\n(legacy lr-c tg (like-param-refined c) refuse (why \"w\"))"))]
        [fail2 (decl-of (bytes-append tg-cols #"  (refine (k (option uid))))\n(legacy lr-c tg (or (is-null k) (in c (lits \"x\"))) refuse (why \"w\"))"))]
        [pass (decl-of (bytes-append tg-cols #"  (refine (k (option uid))))\n(legacy lr-c tg (or (is-null c) (like-param-refined c)) refuse (why \"w\"))"))])
    (check-true (string-contains? fail "(define g2s.nullable-unrefined.tg.c ") "mentions c, no NULL handling")
    (check-true (string-contains? fail2 "(define g2s.nullable-unrefined.tg.c ") "NULL handling of another column only")
    (check-false (string-contains? pass "g2s.nullable-unrefined.tg.c") "(is-null c) disjunct covers c"))
  ;; must-fail 2: an (option T') refine whose T' does not narrow the column type; pass twins: the
  ;; column type itself, an alias of it and a narrowing newtype
  (let ([fail (decl-of (bytes-append tg-cols #"  (refine (c (option t255)) (k (option t255))))"))]
        [fail2 (decl-of (bytes-append tg-cols #"  (refine (c (option t255)) (k (option (int 64 signed)))))"))]
        [pass (decl-of (bytes-append #"(type kk (int 32 signed))\n" tg-cols #"  (refine (c (option t255)) (k (option kk))))"))]
        [pass2 (decl-of (bytes-append tg-cols #"  (refine (c (option t255)) (k (option uid))))"))])
    (check-true (string-contains? fail "(define g2s.refine-widens.tg.k ") "text for an int column")
    (check-true (string-contains? fail2 "(define g2s.refine-widens.tg.k ") "a wider int")
    (check-false (string-contains? fail "g2s.nullable-unrefined.tg.k") "still an option refine")
    (check-false (string-contains? pass "g2s.refine-widens") "an alias of the column type")
    (check-false (string-contains? pass2 "g2s.refine-widens") "a narrowing newtype")
    (check-false (string-contains? txt "g2s.refine-widens") "the small module's refines all narrow"))
  ;; G2-19: a table form without (columns ...) takes q-import's columns
  (let ([d2 (module-decls (read-shen-forms #"(table issue_followers (db tenant))")
                          #:imported (lambda (db tb) (list 'columns (list 'issue_id '(int 32 signed) 'not-null))))])
    (check-equal? (field 'columns (cddr (car (decls-tables d2)))) '((issue_id (int 32 signed) not-null))))
  ;; ... and one that states (columns ...) must state the imported facts (K4); pass twin: equal facts
  (let ([imp (lambda (db tb) (list 'columns (list 'issue_id '(int 32 signed) 'null)))])
    (check-exn #rx"differ from the imported schema facts at column issue_id"
               (lambda () (module-decls (read-shen-forms #"(table issue_followers (db tenant) (columns (issue_id (int 32 signed) not-null)))") #:imported imp)))
    (check-not-exn (lambda () (module-decls (read-shen-forms #"(table issue_followers (db tenant) (columns (issue_id (int 32 signed) null)))") #:imported imp))))
  ;; the schema PATH stays under SCHEMA-ROOT
  (for ([pth '("/etc/schema.json" "../x/schema.json" "a/../../schema.json")])
    (check-exn #rx"must stay under SCHEMA-ROOT"
               (lambda () ((schema-columns (read-shen-forms (string->bytes/utf-8 (format "(database tenant (schema ~s (sha256 \"00\")))" pth))) "/tmp")
                           'tenant 'issue))))
  ;; (option T') on a NOT NULL column widens it (admits NULL); pass twin on a nullable column
  (let ([fail (decl-of #"(table tn (db tenant) (columns (a (int 32 signed) not-null)) (refine (a (option (int 32 signed)))))")]
        [pass (decl-of #"(table tn (db tenant) (columns (a (int 32 signed) null)) (refine (a (option (int 32 signed)))))")])
    (check-true (string-contains? fail "(define g2s.refine-widens.tn.a ") "option on a NOT NULL column")
    (check-false (string-contains? pass "g2s.refine-widens") "option on a nullable column"))
  (define pt (props-text t d))
  (check-true (string-contains? pt "(put seq-num g2s.range [-2147483648 2147483647])"))
  (check-true (string-contains? pt "(put issue g2s.kind table)"))
  (check-true (string-contains? pt "(set g2s.sir-ctors [none some])"))
  ;; byte-stable
  (check-equal? (decl-text t (module-decls (read-shen-forms src))) txt)
  ;; G2S-03c: page rows cross the option<->nl boundary; page queries get (qpage T) and no (qres Q);
  ;; a declared cursor type is a cursor-ty
  (has "X : (prow issue);")
  (has "[dot X pseq] : (expr (option seq-num) nn);")
  (has "[dot X seq_num] : (expr seq-num nn);")
  (let ([txt3 (decl-text t (module-decls (read-shen-forms
                                           #"(type uid (newtype (int 32 signed (min 1))))
(type icur (cursor qp (keys (id f8-cursor)) (scope uid)))
(type irow (record (id uid always)))
(table tb (db tenant) (columns (id uid not-null)))
(table tc (db tenant) (columns (id uid not-null)))
(query qp (db tenant) (params (p uid)) (body (keyset (where (from tb i) (= i.id p)) (order i.id) (cursor c) (limit l) (probe 1))) (result (page irow)) (cardinality many))
(query qr (db tenant) (params (p uid)) (body (keyset (from tb i) (order i.id))) (result (page (row tc))) (cardinality many))
(query qt (db tenant) (params (p uid)) (body (keyset (from tb i) (order i.id))) (result (page (row tb))) (cardinality many))
(query qj (db tenant) (params (p uid)) (body (keyset (join (from tb i) (from tc j) (= i.id j.id)) (order i.id))) (result (page irow)) (cardinality many))
(query qs (db tenant) (params (p uid)) (body (select (from tb i) (x i.id))) (result (record (x uid always))) (cardinality one))")))])
    (check-true (string-contains? txt3 "icur : cursor-ty;"))
    (check-true (string-contains? txt3 "[qcall qp A1] : (qpage tb);") "rows of the body's one table")
    (check-false (string-contains? txt3 "(qres qp)") "a page query is not read-one readable")
    (check-false (string-contains? txt3 "(qpage tc)") "(page (row tc)) over `from tb`: no facts (DECIDE 2026-12-10b)")
    (check-false (string-contains? txt3 "[qcall qr") "a page row table that disagrees with the body: no facts")
    (check-true (string-contains? txt3 "query qr: a page whose rows are not one table's"))
    (check-true (string-contains? txt3 "[qcall qt A1] : (qpage tb);") "(page (row T)) agreeing with the body's `from`")
    (check-false (string-contains? txt3 "[qcall qj") "a joined page has no row table: no facts")
    (check-true (string-contains? txt3 "query qj: a page whose rows are not one table's"))
    (check-true (string-contains? txt3 "[qcall qs A1] : (qres qs);")))
  (check-true (string-contains? (props-text t d) "(put issue g2s.columns [id seq_num pseq name])"))
  ;; G2S-03b b-kir: kir-sig's type-table judgments on the DSL spelling; an ill-formed declaration
  ;; gets a comment and no facts (and no T-RANGE bounds in the props file)
  (define (dp s) (let ([f (car (read-shen-forms s))]) (decl-problem t (list (list (cadr f) (caddr f)) '(small (int 8 signed)) '(tx (text (len 9 char) utf8mb4 utf8mb4_bin))) (caddr f))))
  (for ([ok '(#"(type x (int 8 signed))" #"(type x (int 8 signed (min -128) (max 127)))" #"(type x (int 64 unsigned))"
              #"(type x (int 24 unsigned (min 1)))" #"(type x (newtype (int 32 signed (min 1))))" #"(type x (newtype small))"
              #"(type x (enum (storage int) (on 1) (off 0)))" #"(type x (enum (storage mysql-enum) (bug) (task)))"
              #"(type x (enum (storage string) (a \"a\" (wire \"A\")) (b \"b\" (wire \"B\"))))" #"(type x (enum-open a b))"
              #"(type x (text (len 9 char) utf8mb4 utf8mb4_bin))" #"(type x (bool strict01))")])
    (check-false (dp ok) (format "~a" ok)))
  (for ([bad '(#"(type x (int 12 signed))" #"(type x (int 8 sgned))" #"(type x (int 8 signed (min -129)))"
               #"(type x (int 8 unsigned (max 256)))" #"(type x (int 8 signed (min 5) (max 4)))" #"(type x (int 8 signed (min 1) (min 2)))"
               #"(type x (newtype tx))" #"(type x (newtype (text (len 9 char) utf8mb4 utf8mb4_bin)))" #"(type x (newtype nosuch))"
               #"(type x (enum (storage float) (on 1)))" #"(type x (enum (on 1)))" #"(type x (enum (storage int)))"
               #"(type x (enum (storage int) (on 1) (on 0)))" #"(type x (enum (storage int) (on 1) (off 1)))"
               #"(type x (enum (storage int) (on \"1\")))" #"(type x (enum (storage mysql-enum) (bug \"bug \")))"
               #"(type x (enum (storage string) (a \"a\" (wire \"A\")) (b \"b\")))" #"(type x (enum-open))" #"(type x (enum-open a a))")])
    (check-true (string? (dp bad)) (format "~a" bad)))
  (let* ([d2 (module-decls (read-shen-forms #"(type x (int 8 signed (min -200)))\n(type y (int 12 signed))\n(type z (int 8 signed))"))]
         [txt (decl-text t d2)] [pr (props-text t d2)])
    (check-true (string-contains? txt "x: ill-formed declaration (int min/max leave the width range)"))
    (check-true (string-contains? txt "y: ill-formed declaration (int needs a width"))
    (check-false (regexp-match? #rx"datatype [xy]" txt))
    (check-true (string-contains? txt "(datatype z"))
    (check-false (regexp-match? #rx"put [xy] g2s.range" pr))
    (check-true (string-contains? pr "(put z g2s.range [-128 127])"))))
