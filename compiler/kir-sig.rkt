#lang racket/base
;; K-IR signature (G1-DESIGN §2): the static input that defines the proof domain.
;;
;; Trusted. This module parses and validates the REQUIRED `signature` key of a
;; spec and exposes it as data: names and sorts, the per-cell domain, the
;; diagnostic model keys, the flat word layout of the frame (G1-14: the worker
;; ABI is derived from these names and lengths; the `wire` and `c_aliases`
;; compatibility shims are gone and are rejected as unknown keys), the conserved field and
;; the contract table (contract name -> integer coefficient k, meaning
;; "sum(field') = sum(field) + k * delta"), and named access to the positional
;; state columns of each transition row.
;;
;; It contains no application names and no defaults for them: every name comes
;; from the spec. Specs without a signature are rejected; old-style test specs
;; get one from the test-only fixture compiler/test-fixtures/legacy-signature.rkt.
;;
;; Row shape (unchanged positional JSON rows, so existing consumers keep working):
;;   [name, guard, col_0 ... col_{k-1}, contract, effects]
;; where col_i is the update expression of state field i in signature order.
(require racket/list racket/string "diagnostics.rkt")
(provide (struct-out sig) (struct-out sig-field) (struct-out sig-port)
         parse-signature
         int64-min int64-max sig-keywords
         sig-state-names sig-input-names sig-names sig-sort sig-field-ref
         sig-diag-keys sig-model-keys sig-cell-bounds sig-input-bounds
         sig-in-words sig-out-words
         sig-conserved sig-contract-coefficient
         sig-row-arity sig-row-name sig-row-guard sig-row-columns sig-row-column
         sig-row-contract sig-row-effects)

(define int64-max (sub1 (expt 2 63)))
(define int64-min (- (expt 2 63)))

;; fields: list of sig-field in state order. selector: sig-port. inputs: list of
;; sig-port. reject: the output tag's reject value. contracts: alist (name . k)
;; sorted by name. The cell count is each field's len (G2-07: no top-level key).
(struct sig (fields selector inputs reject contracts) #:transparent)
;; delta: #f, or the name of the input that moves the field's sum.
(struct sig-field (name len min max diag delta) #:transparent)
(struct sig-port (name min max) #:transparent)

;; Names become K-IR variables, C identifiers and (CamelCased) Erlang variables.
;; They may not be K-IR operators, C99 keywords or Erlang reserved words.
(define sig-keywords
  '("and" "get" "set" "sum" "true" "false"
    "auto" "break" "case" "char" "const" "continue" "default" "do" "double" "else"
    "enum" "extern" "float" "for" "goto" "if" "inline" "int" "long" "register"
    "restrict" "return" "short" "signed" "sizeof" "static" "struct" "switch"
    "typedef" "union" "unsigned" "void" "volatile" "while"
    "after" "andalso" "band" "begin" "bnot" "bor" "bsl" "bsr" "bxor" "catch"
    "cond" "div" "end" "fun" "let" "maybe" "not" "of" "or" "orelse" "receive"
    "rem" "try" "when" "xor"))

(define ident-rx #px"^[a-z][a-z0-9_]*$")

(define (fail rule fmt . args)
  (parameterize ([current-stage "signature"] [current-rule rule])
    (raise-diagnostic (apply format fmt args))))

(define (obj? x) (and (hash? x) (for/and ([k (in-hash-keys x)]) (symbol? k))))

(define (need-obj where x)
  (unless (obj? x) (fail "shape" "~a must be a JSON object" where))
  x)

(define (only-keys where h required optional)
  (for ([k required])
    (unless (hash-has-key? h k) (fail "shape" "~a is missing key ~a" where k)))
  (for ([k (in-list (sort (hash-keys h) symbol<?))])
    (unless (or (memq k required) (memq k optional))
      (fail "shape" "~a has unknown key ~a" where k))))

(define (ident where x)
  (unless (and (string? x) (regexp-match? ident-rx x))
    (fail "name" "~a must match [a-z][a-z0-9_]*, got ~s" where x))
  (when (member x sig-keywords) (fail "name" "~a may not be the keyword ~s" where x))
  x)

(define (int64 where x)
  (unless (and (exact-integer? x) (<= int64-min x int64-max))
    (fail "range" "~a must be an int64, got ~s" where x))
  x)

(define (bounds where h)
  (define lo (int64 (format "~a.min" where) (hash-ref h 'min int64-min)))
  (define hi (int64 (format "~a.max" where) (hash-ref h 'max int64-max)))
  (unless (<= lo hi) (fail "range" "~a has min ~a > max ~a" where lo hi))
  (values lo hi))

(define (port where h)
  (need-obj where h)
  (only-keys where h '(name) '(min max))
  (define-values (lo hi) (bounds where h))
  (sig-port (ident (format "~a.name" where) (hash-ref h 'name)) lo hi))

(define (unique! rule what xs)
  (let loop ([xs xs] [seen '()])
    (unless (null? xs)
      (when (member (car xs) seen) (fail rule "duplicate ~a ~s" what (car xs)))
      (loop (cdr xs) (cons (car xs) seen)))))

;; len0: state[0].len once it is validated (#f while parsing state[0]). Every
;; field's len is an integer in 1..64 and all fields share one length (G1 frame
;; shape, unchanged; per-field lengths are G2-13's type language).
(define (parse-field len0 i h)
  (define where (format "signature.state[~a]" i))
  (need-obj where h)
  (only-keys where h '(name len diag min max) '(conserved))
  (define len (hash-ref h 'len))
  (unless (and (exact-integer? len) (<= 1 len 64))
    (fail "len" "~a.len must be an integer in 1..64, got ~s" where len))
  (unless (or (not len0) (equal? len len0))
    (fail "len" "~a.len is ~s but signature.state[0].len is ~a" where len len0))
  (define-values (lo hi) (bounds where h))
  (define delta
    (and (hash-has-key? h 'conserved)
         (let ([c (need-obj (format "~a.conserved" where) (hash-ref h 'conserved))])
           (only-keys (format "~a.conserved" where) c '(delta) '())
           (ident (format "~a.conserved.delta" where) (hash-ref c 'delta)))))
  (sig-field (ident (format "~a.name" where) (hash-ref h 'name)) len lo hi
             (ident (format "~a.diag" where) (hash-ref h 'diag)) delta))

;; spec: a jsexpr object (symbol keys) with `transitions` and `signature`. Other
;; top-level keys are not read here (a deprecated cell-count alias is checked,
;; reject-only, by the untrusted compiler/spec-compat.rkt).
(define (parse-signature spec)
  (unless (obj? spec) (fail "shape" "spec must be a JSON object"))
  (unless (hash-has-key? spec 'signature)
    (fail "missing" "spec has no signature; the signature block is required"))
  (define s (need-obj "signature" (hash-ref spec 'signature)))
  (only-keys "signature" s '(state selector input output contracts) '())
  (define state (hash-ref s 'state))
  (unless (and (list? state) (pair? state))
    (fail "shape" "signature.state must be a non-empty array"))
  (define field0 (parse-field #f 0 (car state)))
  (define fields
    (cons field0 (for/list ([h (cdr state)] [i (in-naturals 1)])
                   (parse-field (sig-field-len field0) i h))))
  (define selector (port "signature.selector" (hash-ref s 'selector)))
  (unless (and (equal? (sig-port-min selector) int64-min) (equal? (sig-port-max selector) int64-max))
    (fail "range" "signature.selector takes no min/max"))
  (define input-list (hash-ref s 'input))
  (unless (list? input-list) (fail "shape" "signature.input must be an array"))
  (define inputs (for/list ([h input-list] [i (in-naturals)])
                   (port (format "signature.input[~a]" i) h)))
  (define out (need-obj "signature.output" (hash-ref s 'output)))
  (only-keys "signature.output" out '(tag) '())
  (define tag (need-obj "signature.output.tag" (hash-ref out 'tag)))
  (only-keys "signature.output.tag" tag '(reject) '())
  (define reject (int64 "signature.output.tag.reject" (hash-ref tag 'reject)))
  (unless (< reject 0)
    (fail "range" "signature.output.tag.reject must be negative (tags are row indices), got ~a" reject))
  ;; Names are unique across the whole frame.
  (define names (append (map sig-field-name fields) (list (sig-port-name selector))
                        (map sig-port-name inputs)))
  (unique! "name" "name" names)
  ;; Conserved field: at most one (a row has a single contract column); its
  ;; delta is a declared input.
  (define conserved (filter sig-field-delta fields))
  (when (> (length conserved) 1)
    (fail "contract" "at most one state field may be conserved"))
  (for ([f conserved])
    (unless (member (sig-field-delta f) (map sig-port-name inputs))
      (fail "contract" "conserved delta ~s of ~s is not a declared input"
            (sig-field-delta f) (sig-field-name f))))
  ;; Contract table: name -> integer coefficient.
  (define ctab (need-obj "signature.contracts" (hash-ref s 'contracts)))
  (when (zero? (hash-count ctab)) (fail "contract" "signature.contracts must not be empty"))
  (define contracts
    (for/list ([k (in-list (sort (hash-keys ctab) symbol<?))])
      (define name (symbol->string k))
      (define coef (hash-ref ctab k))
      (unless (and (exact-integer? coef) (<= -64 coef 64))
        (fail "contract" "contract ~s coefficient must be an integer in -64..64, got ~s" name coef))
      (when (and (null? conserved) (not (zero? coef)))
        (fail "contract" "contract ~s has coefficient ~a but no state field is conserved" name coef))
      (cons name coef)))
  (define result (sig fields selector inputs reject contracts))
  ;; Diagnostic model keys must be unique (diag stems + index, and input names).
  (unique! "diag" "diagnostic key" (sig-model-keys result))
  (check-rows! result (hash-ref spec 'transitions #f))
  result)

(define (check-rows! s rows)
  (unless (list? rows) (fail "row" "transitions must be an array"))
  (define arity (sig-row-arity s))
  (for ([row rows] [i (in-naturals)])
    (unless (and (list? row) (= (length row) arity))
      (fail "row" "transition ~a must have ~a columns [name, guard, ~a, contract, effects]"
            i arity (string-join (sig-state-names s) ", ")))
    (unless (string? (sig-row-name s row))
      (fail "row" "transition ~a name must be a string" i))
    (unless (assoc (sig-row-contract s row) (sig-contracts s))
      (fail "contract" "transition ~a contract ~s is not in signature.contracts"
            i (sig-row-contract s row)))))

;; ---- Names and sorts -------------------------------------------------------
(define (sig-state-names s) (map sig-field-name (sig-fields s)))
(define (sig-input-names s) (map sig-port-name (sig-inputs s)))
(define (sig-names s)
  (append (sig-state-names s) (list (sig-port-name (sig-selector s))) (sig-input-names s)))
;; 'array for state fields, 'int for the selector and inputs, #f otherwise.
(define (sig-sort s name)
  (cond [(member name (sig-state-names s)) 'array]
        [(member name (cons (sig-port-name (sig-selector s)) (sig-input-names s))) 'int]
        [else #f]))
(define (sig-field-ref s name)
  (or (findf (lambda (f) (equal? (sig-field-name f) name)) (sig-fields s))
      (error 'kir-sig "unknown state field ~s" name)))

;; ---- Domain and diagnostics ------------------------------------------------
;; Cell keys, field-major: diag stem followed by the cell index.
(define (sig-diag-keys s)
  (for*/list ([f (sig-fields s)] [i (in-range (sig-field-len f))])
    (format "~a~a" (sig-field-diag f) i)))
;; The counterexample model: the inputs by name, then every cell.
(define (sig-model-keys s) (append (sig-input-names s) (sig-diag-keys s)))
;; (list diag-key min max) per cell, field-major.
(define (sig-cell-bounds s)
  (for*/list ([f (sig-fields s)] [i (in-range (sig-field-len f))])
    (list (format "~a~a" (sig-field-diag f) i) (sig-field-min f) (sig-field-max f))))
;; (list name min max) per input, in signature order.
(define (sig-input-bounds s)
  (for/list ([p (sig-inputs s)]) (list (sig-port-name p) (sig-port-min p) (sig-port-max p))))

;; ---- Word layout -----------------------------------------------------------
;; A word is (list name index): a state field's name and cell index, or a
;; scalar's name and #f; the output tag, which has no name, is (list #f #f).
;; In: state fields flattened in signature order, then the selector, then the
;; inputs. Out: state (the same words at the same offsets), then the tag.
(define (state-words s)
  (for*/list ([f (sig-fields s)] [i (in-range (sig-field-len f))]) (list (sig-field-name f) i)))
(define (sig-in-words s)
  (append (state-words s) (list (list (sig-port-name (sig-selector s)) #f))
          (for/list ([p (sig-inputs s)]) (list (sig-port-name p) #f))))
(define (sig-out-words s) (append (state-words s) (list (list #f #f))))

;; ---- Contracts -------------------------------------------------------------
(define (sig-conserved s) (findf sig-field-delta (sig-fields s)))
(define (sig-contract-coefficient s name)
  (cond [(assoc name (sig-contracts s)) => cdr]
        [else (error 'kir-sig "unknown contract ~s" name)]))

;; ---- Named state columns of a positional row -------------------------------
(define (sig-row-arity s) (+ 4 (length (sig-fields s))))
(define (sig-row-name s row) (first row))
(define (sig-row-guard s row) (second row))
;; alist (state-name . update-expr) in signature order.
(define (sig-row-columns s row)
  (for/list ([name (sig-state-names s)] [col (in-list (drop row 2))]) (cons name col)))
(define (sig-row-column s row name)
  (cond [(assoc name (sig-row-columns s row)) => cdr]
        [else (error 'kir-sig "unknown state field ~s" name)]))
(define (sig-row-contract s row) (list-ref row (+ 2 (length (sig-fields s)))))
(define (sig-row-effects s row) (list-ref row (+ 3 (length (sig-fields s)))))

;; ---- Tests (neutral names only; spec-specific tests live with the fixture) ----
(module+ test
  (require rackunit)
  (define (field name diag [extra (hasheq)])
    (for/fold ([h (hasheq 'name name 'len 2 'min 0 'max 7 'diag diag)])
              ([(k v) (in-hash extra)])
      (hash-set h k v)))
  (define base-sig
    (hasheq 'state (list (field "xs" "x" (hasheq 'conserved (hasheq 'delta "qty")))
                         (field "ys" "y" (hasheq 'max 1)))
            'selector (hasheq 'name "op")
            'input (list (hasheq 'name "src") (hasheq 'name "qty"))
            'output (hasheq 'tag (hasheq 'reject -1))
            'contracts (hasheq 'keep 0 'grow 1 'shrink -1)))
  (define base-rows
    (list (list "inc" #t '("set" "xs" "src" 1) "ys" "grow" '())
          (list "nop" #t "xs" "ys" "keep" '())))
  (define (spec [s base-sig] #:rows [rows base-rows])
    (hasheq 'transitions rows 'signature s))
  (define (sig-set path v [s base-sig])
    (if (null? (cdr path)) (hash-set s (car path) v)
        (hash-set s (car path) (sig-set (cdr path) v (hash-ref s (car path))))))
  (define (state-set i k v)
    (hash-set base-sig 'state (list-update (hash-ref base-sig 'state) i (lambda (h) (hash-set h k v)))))
  (define-syntax-rule (rejects expected body)
    (check-exn (lambda (e) (and (exn:diagnostic? e)
                                (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "signature")
                                (equal? (hash-ref (exn:diagnostic-payload e) 'rule) expected)))
               (lambda () body)))

  ;; Well-formed signature.
  (define s (parse-signature (spec)))
  (check-equal? (sig-names s) '("xs" "ys" "op" "src" "qty"))
  (check-equal? (map (lambda (x) (sig-sort s x)) '("xs" "op" "qty" "zz")) '(array int int #f))
  (check-equal? (sig-diag-keys s) '("x0" "x1" "y0" "y1"))
  (check-equal? (sig-model-keys s) '("src" "qty" "x0" "x1" "y0" "y1"))
  (check-equal? (sig-cell-bounds s) '(("x0" 0 7) ("x1" 0 7) ("y0" 0 1) ("y1" 0 1)))
  (check-equal? (sig-input-bounds s) `(("src" ,int64-min ,int64-max) ("qty" ,int64-min ,int64-max)))
  (check-equal? (sig-in-words s) '(("xs" 0) ("xs" 1) ("ys" 0) ("ys" 1) ("op" #f) ("src" #f) ("qty" #f)))
  (check-equal? (sig-out-words s) '(("xs" 0) ("xs" 1) ("ys" 0) ("ys" 1) (#f #f)))
  (check-equal? (sig-field-name (sig-conserved s)) "xs")
  (check-equal? (sig-field-delta (sig-conserved s)) "qty")
  (check-equal? (sig-contracts s) '(("grow" . 1) ("keep" . 0) ("shrink" . -1)))
  (check-equal? (sig-contract-coefficient s "shrink") -1)
  (check-equal? (sig-reject s) -1)
  (define r (first base-rows))
  (check-equal? (sig-row-columns s r) '(("xs" . ("set" "xs" "src" 1)) ("ys" . "ys")))
  (check-equal? (sig-row-column s r "ys") "ys")
  (check-equal? (list (sig-row-name s r) (sig-row-guard s r) (sig-row-contract s r) (sig-row-effects s r))
                '("inc" #t "grow" ()))
  ;; Parsing is a function of the spec (deterministic).
  (check-equal? (parse-signature (spec)) s)

  ;; Shape variants: one and three state fields, rows sized by the signature.
  (define cxs (field "xs" "x" (hasheq 'conserved (hasheq 'delta "qty"))))
  (define s1 (parse-signature
              (spec (sig-set '(state) (list cxs))
                    #:rows (list (list "nop" #t "xs" "keep" '())))))
  (check-equal? (sig-row-arity s1) 5)
  (check-equal? (sig-in-words s1) '(("xs" 0) ("xs" 1) ("op" #f) ("src" #f) ("qty" #f)))
  (define s3 (parse-signature
              (spec (sig-set '(state) (list cxs (field "ys" "y") (field "zs" "z")))
                    #:rows (list (list "nop" #t "xs" "ys" '("set" "zs" 0 1) "keep" '())))))
  (check-equal? (sig-row-column s3 (list "nop" #t "xs" "ys" '("set" "zs" 0 1) "keep" '()) "zs")
                '("set" "zs" 0 1))
  (check-equal? (sig-diag-keys s3) '("x0" "x1" "y0" "y1" "z0" "z1"))
  (rejects "row" (parse-signature (spec (sig-set '(state) (list cxs)))))

  ;; The signature is required.
  (rejects "missing" (parse-signature (hasheq 'transitions base-rows)))
  ;; All fields share one len (G2-07: compared with state[0], not a top-level
  ;; key; the G1-04 top-level-key control moved to compiler/spec-compat.rkt).
  (rejects "len" (parse-signature (spec (state-set 1 'len 3))))
  (rejects "len" (parse-signature (spec (state-set 0 'len 3))))
  ;; len in 1..64, an integer.
  (rejects "len" (parse-signature (spec (state-set 0 'len 0))))
  (rejects "len" (parse-signature (spec (state-set 0 'len 65))))
  (rejects "len" (parse-signature (spec (state-set 0 'len "2"))))
  (rejects "len" (parse-signature (spec (state-set 1 'len 2.0))))
  (rejects "len" (parse-signature (spec (hash-set base-sig 'state
                                                  (list (field "xs" "x" (hasheq 'len 65 'conserved (hasheq 'delta "qty")))
                                                        (field "ys" "y" (hasheq 'len 65)))))))
  (check-equal? (map sig-field-len (sig-fields (parse-signature
                                                (spec (hash-set base-sig 'state
                                                                (list (field "xs" "x" (hasheq 'len 64 'conserved (hasheq 'delta "qty")))
                                                                      (field "ys" "y" (hasheq 'len 64))))))))
                '(64 64))
  ;; Top-level keys other than signature and transitions are not read: the
  ;; parse is the same with or without them.
  (check-equal? (parse-signature (hash-set (spec) 'module "m")) s)
  (check-equal? (parse-signature (hash-set (spec) 'cells 99)) s)
  ;; min/max in int64, min <= max.
  (rejects "range" (parse-signature (spec (state-set 0 'max (expt 2 63)))))
  (rejects "range" (parse-signature (spec (state-set 0 'min (- -1 (expt 2 63))))))
  (rejects "range" (parse-signature (spec (state-set 0 'min 8))))
  (rejects "range" (parse-signature (spec (state-set 0 'max "7"))))
  (rejects "range" (parse-signature (spec (sig-set '(output tag reject) 0))))
  (rejects "range" (parse-signature (spec (sig-set '(selector min) 0))))
  ;; Names: identifiers, unique, not keywords.
  (rejects "name" (parse-signature (spec (state-set 1 'name "xs"))))
  (rejects "name" (parse-signature (spec (sig-set '(selector name) "src"))))
  (rejects "name" (parse-signature (spec (state-set 1 'name "get"))))
  (rejects "name" (parse-signature (spec (sig-set '(selector name) "case"))))
  (rejects "name" (parse-signature (spec (sig-set '(selector name) "Op"))))
  ;; Diagnostic keys must be unique.
  (rejects "diag" (parse-signature (spec (state-set 1 'diag "x"))))
  (rejects "diag" (parse-signature (spec (sig-set '(input) (list (hasheq 'name "x1")
                                                                 (hasheq 'name "qty"))))))
  ;; Strict shape: required and unknown keys.
  (rejects "shape" (parse-signature (spec (hash-remove base-sig 'contracts))))
  (rejects "shape" (parse-signature (spec (hash-set base-sig 'extra 1))))
  (rejects "shape" (parse-signature (spec (state-set 0 'limit 1))))
  (rejects "shape" (parse-signature (spec (hash-remove base-sig 'output))))
  ;; G1-14: the compatibility shims are gone; a leftover `wire` or `c_aliases`
  ;; is an unknown key, not silently ignored.
  (rejects "shape" (parse-signature (spec (state-set 0 'wire "w"))))
  (rejects "shape" (parse-signature (spec (sig-set '(selector wire) "o"))))
  (rejects "shape" (parse-signature (spec (sig-set '(input) (list (hasheq 'name "src" 'wire "s")
                                                                  (hasheq 'name "qty"))))))
  (rejects "shape" (parse-signature (spec (sig-set '(output tag wire) "r"))))
  (rejects "shape" (parse-signature (spec (hash-set base-sig 'c_aliases (hasheq 'NUM_CELLS "xs.len")))))
  (rejects "shape" (parse-signature (spec (sig-set '(state) '()))))
  ;; Contracts: rows use declared names; coefficients are small integers;
  ;; the conserved delta is an input; nonzero coefficients need a conserved field.
  (rejects "contract" (parse-signature (spec #:rows (list (list "nop" #t "xs" "ys" "steal" '())))))
  (rejects "contract" (parse-signature (spec (sig-set '(contracts grow) 1.5))))
  (rejects "contract" (parse-signature (spec (sig-set '(contracts) (hasheq)))))
  (rejects "contract" (parse-signature (spec (state-set 0 'conserved (hasheq 'delta "op")))))
  (rejects "contract" (parse-signature (spec (state-set 1 'conserved (hasheq 'delta "qty")))))
  (rejects "shape" (parse-signature (spec (state-set 0 'conserved #f))))
  (check-not-exn (lambda () (parse-signature
                             (spec (sig-set '(contracts) (hasheq 'keep 0)
                                            (hash-set base-sig 'state
                                                      (list (field "xs" "x") (field "ys" "y"))))
                                   #:rows (list (list "nop" #t "xs" "ys" "keep" '()))))))
  (rejects "contract" (parse-signature
                       (spec (hash-set base-sig 'state (list (field "xs" "x") (field "ys" "y")))
                             #:rows (list (list "nop" #t "xs" "ys" "keep" '())))))
  ;; Rows must be an array of signature-sized rows with string names.
  (rejects "row" (parse-signature (hash-remove (spec) 'transitions)))
  (rejects "row" (parse-signature (spec #:rows (list (list 7 #t "xs" "ys" "keep" '()))))))
