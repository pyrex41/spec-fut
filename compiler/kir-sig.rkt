#lang racket/base
;; K-IR signature (G1-DESIGN §2): the static input that defines the proof domain.
;;
;; Trusted. This module parses and validates the REQUIRED `signature` key of a
;; spec and exposes it as data: names and sorts, the per-cell domain, the
;; diagnostic model keys, the flat word layout of the frame (G1-14: the worker
;; ABI is derived from these names and lengths; the `wire` and `c_aliases`
;; compatibility shims are gone and are rejected as unknown keys), each field's
;; optional conserved delta and the raw contract table object, and named access
;; to the positional state columns of each transition row. The contract rules
;; (at most one conserved field, its delta an input, coefficients, each row's
;; contract in the table) and the contract accessors are in the support-class
;; plugin compiler/kir-contracts.rkt (G2-37), which kir-verify calls right after
;; parse-signature; this module cannot require it (it is in the emitters' import
;; closure, checks/check-emitter-purity.rkt).
;;
;; G2-13 (G2-DESIGN §2.1; G2-LANGUAGE §1, §6, §10): the type language. A spec may
;; carry a top-level `types` table (name -> type). A state field, the selector, an
;; input and an output field may give a `type` (a table name or an inline type)
;; instead of min/max. Every type is checked here for a known constructor, the
;; constructor's key set and resolvable, acyclic references, and every enum for
;; its spellings. Only the single-word types erase here, to the bounds the
;; G1 consumers already read: int (bits, signed, min/max), newtype of an int,
;; bool (0..1), enum (codes 0..k-1) and, for the selector only, enum_open
;; (unconstrained; codes outside the set take the reject path). Any other type in
;; a signature position is rejected until its erasure lands (G2-15); the remaining
;; constructors' parameters are the elaborator's, codec's and importer's to check.
;; A typed selector's codes are the transition rows in order. Per-field `len` is
;; 1..1024 and may differ between fields. `output.fields`/`reject_values`,
;; `effects.ports` and `assumes` are parsed into the sig. `__` is banned in every
;; name.
;;
;; G2-16 (G2-DESIGN §2.1, §5.2.3): outputs O and effect request slots E. The
;; output frame is state, tag, then one word per output field (O), then one word
;; per effect slot (E), each a one-word port like an input. Slots are the
;; elaborator's erasure of the port ops that declare `max_per_step` (m slots of
;; option(in) each, kir-rules.rkt); a slot is named after its port, and a spec
;; whose ports declare slots that were not elaborated is refused. Each row gives
;; one int expression per O and E word after its effects column. On reject every
;; O word is its reject_values entry or its minimum, and every E word its minimum,
;; the canonical filler c(T) (none). `output.wf` holds the elaborator's wf_T
;; conjuncts over the O and E words (kir-verify obliges them). Undeclared, there
;; are no O or E words and rows keep the G1 arity, so the frame is G1's (KM-15).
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
         sig-in-words sig-out-words sig-tail sig-tail-rejects
         sig-row-arity sig-row-name sig-row-guard sig-row-columns sig-row-column
         sig-row-contract sig-row-effects sig-row-outs)

(define int64-max (sub1 (expt 2 63)))
(define int64-min (- (expt 2 63)))

;; fields: list of sig-field in state order. selector: sig-port. inputs: list of
;; sig-port. reject: the output tag's reject value. contracts: the
;; signature.contracts object (symbol -> coefficient), checked by kir-contracts.rkt. The cell count is each field's len (G2-07: no top-level key).
;; types: the top-level type table (symbol -> type), empty if absent. outputs:
;; output fields (sig-port), reject-values (symbol -> int64), ports (the
;; effects.ports objects; their bodies are effect-sig's, G2-29) and assumes
;; (legacy predicate ids): all empty when undeclared. wf (G2-15): the elaborator's
;; wf_T conjuncts, K-IR bool expressions over the frame, empty when undeclared.
;; slots (G2-16): the effect request slot words (sig-port); out-wf: the wf_T
;; conjuncts over the O and E words; both empty when undeclared.
(struct sig (fields selector inputs reject contracts types outputs reject-values ports assumes wf slots out-wf)
  #:transparent)
;; delta: #f, or the name of the input that moves the field's sum. type: #f, or
;; the type as written (min/max are then its erased bounds).
(struct sig-field (name len min max diag delta type) #:transparent)
(struct sig-port (name min max type) #:transparent)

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
(define type-name-rx #px"^[A-Za-z][A-Za-z0-9_]*$")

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

(define (ident where x [rx ident-rx])
  (unless (and (string? x) (regexp-match? rx x) (not (regexp-match? #rx"__" x)))
    (fail "name" "~a must match ~a without __, got ~s" where (object-name rx) x))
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

(define (port types where h [role 'input])
  (need-obj where h)
  (only-keys where h '(name) '(min max type leaf))
  (define-values (lo hi t) (typed-bounds types where h role))
  (sig-port (leaf-name where h 'name) lo hi t))

;; G2-15 (G2-DESIGN §2.1): an elaborated word leaf is named <name>__<seg>..., each
;; part an identifier without __, so a leaf name never equals a user-written name.
(define (leaf-name where h key)
  (string-join (for/list ([x (cons (hash-ref h key) (array (format "~a.leaf" where) (hash-ref h 'leaf '())))])
                 (ident (format "~a.~a" where key) x))
               "__"))

;; ---- Type language (G2-13) -------------------------------------------------
;; constructor -> keys allowed next to it in the type object.
(define type-ctors
  '((int min max) (newtype of) (bool wire) (enum storage) (enum_open) (vocab)
    (decimal wire) (float) (text) (date wire) (datetime wire) (timestamp wire)
    (instant wire) (json) (record) (option) (patch) (variant) (array max) (map)
    (cursor)))
(define port-keys '(name kind ops sync phase legacy_phase failure requires_sweeper idempotency
                    dry_run scope_key memo staleness model verify domain delivery crash_points))

;; Checks t and returns its resolution: the type object, names and newtypes
;; followed (a newtype erases to its int). Every type gets a known constructor and
;; its key set; the single-word constructors are checked in full. The bodies of
;; the others are the elaborator's (G2-15): they cannot enter a signature here.
(define (ctor-of u) (for/first ([k (sort (hash-keys u) symbol<?)] #:when (assq k type-ctors)) k))
(define (check-type types where t [seen '()])
  (cond
    [(string? t)
     (define u (hash-ref types (string->symbol t)
                         (lambda () (fail "type" "~a names unknown type ~s" where t))))
     (when (member t seen) (fail "type" "~a: type ~s is cyclic" where t))
     (check-type types (format "types.~a" t) u (cons t seen))]
    [else
     (define ctor (and (obj? t) (ctor-of t)))
     (unless ctor (fail "type" "~a has no known type constructor: ~s" where t))
     (only-keys where t (list ctor) (cdr (assq ctor type-ctors)))
     (define body (hash-ref t ctor))
     (case ctor
       [(newtype) (ident (format "~a.newtype" where) body type-name-rx)
                  (define r (check-type types where (hash-ref t 'of #f) seen))
                  (unless (eq? (ctor-of r) 'int) (fail "type" "~a: newtype must be of an int type" where))
                  r]
       [(int) (int-range where t) t]
       [(bool) (only-keys (format "~a.bool" where) (need-obj (format "~a.bool" where) body) '(storage) '())
               (unless (and (member (hash-ref body 'storage) '("tinyint01" "tinyint_nonzero" "yesno_enum"))
                            (member (hash-ref t 'wire "json_bool") '("json_bool" "yes_no" "zero_one")))
                 (fail "type" "~a: bad bool storage or wire spelling ~s" where t)) t]
       [(enum) (enum-codes where body (hash-ref t 'storage #f)) t]
       [(enum_open) (unless (and (list? body) (pair? body)) (fail "enum" "~a.enum_open is empty" where))
                    (for ([x body]) (ident (format "~a.enum_open" where) x))
                    (unique! "enum" "enum_open symbol" body)
                    t]
       [else t])]))

;; G2-LANGUAGE §1 enum: entries all [sym, store] or all [sym, store, wire];
;; spellings byte-exact and unique. A MySQL ENUM member is not "" (the legacy
;; value, LR-14) and has no trailing space (MySQL strips it).
(define (enum-codes where es storage)
  (define n (and (list? es) (pair? es) (list? (car es)) (length (car es))))
  (unless (and (member storage '("mysql_enum" "string" "int")) n (<= 2 n 3)
               (for/and ([e es]) (and (list? e) (= (length e) n))))
    (fail "enum" "~a: enum needs storage mysql_enum|string|int and uniform [sym, store, wire?] entries" where))
  (for ([e es])
    (ident (format "~a.enum symbol" where) (car e))
    (unless (and (if (equal? storage "int")
                     (and (exact-integer? (cadr e)) (<= int64-min (cadr e) int64-max))
                     (and (string? (cadr e))
                          (not (and (equal? storage "mysql_enum") (regexp-match? #px"^$| $" (cadr e))))))
                 (andmap string? (cddr e)))
      (fail "enum" "~a: enum ~a has a bad store or wire spelling ~s" where (car e) e)))
  (for ([i (in-range n)]) (unique! "enum" (format "~a enum spelling" where) (map (lambda (e) (list-ref e i)) es))))

;; Bounds of a field/port: min/max (G1), or the erased single word of `type`.
;; enum_open only types the selector, which only takes enum or enum_open.
(define (typed-bounds types where h role)
  (define t (hash-ref h 'type #f))
  (define u (and t (check-type types (format "~a.type" where) t)))
  (define c (and u (ctor-of u)))
  (define sel? (eq? role 'selector))
  (define-values (lo hi)
    (cond [(not t) (bounds where h)]
          [(or (hash-has-key? h 'min) (hash-has-key? h 'max)) (fail "shape" "~a has type and min/max" where)]
          [(eq? c 'enum) (values 0 (sub1 (length (hash-ref u 'enum))))]
          [(and sel? (eq? c 'enum_open)) (values int64-min int64-max)]
          [(or sel? (memq c '(enum_open))) (fail "type" "~a may not have type ~s" where t)]
          [(eq? c 'int) (int-range where u)]
          [(eq? c 'bool) (values 0 1)]
          [else (fail "erasure" "~a: type ~s (~a) has no single-word erasure until G2-15" where t c)]))
  (values lo hi t))

;; int{bits,signed} range intersected with min/max; unsigned 64 stops at 2^63-1.
(define (int-range where t)
  (define b (need-obj (format "~a.int" where) (hash-ref t 'int)))
  (only-keys (format "~a.int" where) b '(bits signed) '())
  (define bits (hash-ref b 'bits))
  (unless (and (memv bits '(8 16 24 32 64)) (boolean? (hash-ref b 'signed)))
    (fail "type" "~a.int needs bits in 8,16,24,32,64 and a boolean signed" where))
  (define tlo (if (hash-ref b 'signed) (- (expt 2 (sub1 bits))) 0))
  (define thi (min int64-max (sub1 (expt 2 (if (hash-ref b 'signed) (sub1 bits) bits)))))
  (define-values (lo hi) (bounds where (hasheq 'min (hash-ref t 'min tlo) 'max (hash-ref t 'max thi))))
  (unless (<= tlo lo hi thi) (fail "range" "~a min/max leave the int range ~a..~a" where tlo thi))
  (values lo hi))

(define (unique! rule what xs)
  (let loop ([xs xs] [seen '()])
    (unless (null? xs)
      (when (member (car xs) seen) (fail rule "duplicate ~a ~s" what (car xs)))
      (loop (cdr xs) (cons (car xs) seen)))))

;; Every field's len is an integer in 1..1024; fields may differ (G2-13).
(define (parse-field types i h)
  (define where (format "signature.state[~a]" i))
  (need-obj where h)
  (only-keys where h (if (hash-has-key? h 'type) '(name len diag type) '(name len diag min max))
             '(conserved leaf))
  (define len (hash-ref h 'len))
  (unless (and (exact-integer? len) (<= 1 len 1024))
    (fail "len" "~a.len must be an integer in 1..1024, got ~s" where len))
  (define-values (lo hi t) (typed-bounds types where h 'state))
  (define delta
    (and (hash-has-key? h 'conserved)
         (let ([c (need-obj (format "~a.conserved" where) (hash-ref h 'conserved))])
           (only-keys (format "~a.conserved" where) c '(delta) '())
           (ident (format "~a.conserved.delta" where) (hash-ref c 'delta)))))
  (sig-field (leaf-name where h 'name) len lo hi (leaf-name where h 'diag) delta t))

;; spec: a jsexpr object (symbol keys) with `transitions` and `signature`, and
;; optionally `types`. Other top-level keys are not read here (a deprecated
;; cell-count alias is checked, reject-only, by the untrusted compiler/spec-compat.rkt).
(define (parse-signature spec)
  (unless (obj? spec) (fail "shape" "spec must be a JSON object"))
  (unless (hash-has-key? spec 'signature)
    (fail "missing" "spec has no signature; the signature block is required"))
  (define types (need-obj "types" (hash-ref spec 'types (hasheq))))
  (for ([k (sort (hash-keys types) symbol<?)])
    (ident (format "types key ~a" k) (symbol->string k) type-name-rx)
    (check-type types (format "types.~a" k) (hash-ref types k)))
  (define s (need-obj "signature" (hash-ref spec 'signature)))
  (only-keys "signature" s '(state selector input output contracts) '(effects assumes wf))
  (define state (hash-ref s 'state))
  (unless (and (list? state) (pair? state))
    (fail "shape" "signature.state must be a non-empty array"))
  (define fields (for/list ([h state] [i (in-naturals)]) (parse-field types i h)))
  (define selector (port types "signature.selector" (hash-ref s 'selector) 'selector))
  (unless (or (sig-port-type selector)
              (and (equal? (sig-port-min selector) int64-min) (equal? (sig-port-max selector) int64-max)))
    (fail "range" "signature.selector takes no min/max"))
  (define input-list (hash-ref s 'input))
  (unless (list? input-list) (fail "shape" "signature.input must be an array"))
  (define inputs (for/list ([h input-list] [i (in-naturals)])
                   (port types (format "signature.input[~a]" i) h)))
  (define out (need-obj "signature.output" (hash-ref s 'output)))
  (only-keys "signature.output" out '(tag) '(fields reject_values wf))
  (define tag (need-obj "signature.output.tag" (hash-ref out 'tag)))
  (only-keys "signature.output.tag" tag '(reject) '())
  (define reject (int64 "signature.output.tag.reject" (hash-ref tag 'reject)))
  (unless (< reject 0)
    (fail "range" "signature.output.tag.reject must be negative (tags are row indices), got ~a" reject))
  (define outputs (for/list ([h (array "signature.output.fields" (hash-ref out 'fields '()))] [i (in-naturals)])
                    (port types (format "signature.output.fields[~a]" i) h 'output)))
  (define reject-values (need-obj "signature.output.reject_values" (hash-ref out 'reject_values (hasheq))))
  (for ([k (sort (hash-keys reject-values) symbol<?)] #:when #t [v (in-value (hash-ref reject-values k))])
    (define o (or (findf (lambda (p) (equal? (sig-port-name p) (symbol->string k))) outputs)
                  (fail "shape" "signature.output.reject_values names no output field ~a" k)))
    (unless (and (exact-integer? v) (<= (sig-port-min o) v (sig-port-max o)))
      (fail "range" "signature.output.reject_values.~a is outside its field's bounds: ~s" k v)))
  ;; effects.ports: closed key sets and unique names; port bodies are effect-sig's (G2-29).
  (define effects (need-obj "signature.effects" (hash-ref s 'effects (hasheq 'ports '()))))
  (only-keys "signature.effects" effects '(ports) '(slots))
  (define ports (array "signature.effects.ports" (hash-ref effects 'ports)))
  (for ([h ports] [i (in-naturals)])
    (only-keys (format "signature.effects.ports[~a]" i) (need-obj "signature.effects.ports" h) '(name kind) (cddr port-keys)))
  (define port-names (for/list ([h ports]) (ident "signature.effects.ports name" (hash-ref h 'name))))
  (unique! "name" "port" port-names)
  ;; G2-16: request slots, one word each, named after their port; present iff some
  ;; port op declares max_per_step (the elaborator expands them, kir-rules.rkt).
  (define slots (for/list ([h (array "signature.effects.slots" (hash-ref effects 'slots '()))] [i (in-naturals)])
                  (define p (port types (format "signature.effects.slots[~a]" i) h 'output))
                  (unless (member (hash-ref h 'name) port-names) (fail "shape" "slot ~a names no port" (sig-port-name p)))
                  p))
  (unless (eq? (null? slots) (not (for*/or ([h ports] [o (let ([os (hash-ref h 'ops '())]) (if (list? os) os '()))])
                                     (and (hash? o) (hash-has-key? o 'max_per_step)))))
    (fail "erasure" "effects.ports declare request slots (max_per_step) iff effects.slots holds their words"))
  (define assumes (array "signature.assumes" (hash-ref s 'assumes '())))
  (unless (andmap (lambda (a) (and (string? a) (regexp-match? #px"^[A-Za-z][A-Za-z0-9-]*$" a))) assumes)
    (fail "name" "signature.assumes entries must be legacy predicate ids, got ~s" assumes))
  (unique! "name" "assumption" assumes)
  ;; Names are unique across the whole frame.
  (define names (append (map sig-field-name fields) (list (sig-port-name selector))
                        (map sig-port-name inputs) (map sig-port-name outputs) (map sig-port-name slots)))
  (unique! "name" "name" names)
  ;; The contract table's entries are checked by kir-contracts.rkt (G2-37).
  (define contracts (need-obj "signature.contracts" (hash-ref s 'contracts)))
  (define result (sig fields selector inputs reject contracts types outputs reject-values ports assumes
                      (array "signature.wf" (hash-ref s 'wf '())) slots (array "signature.output.wf" (hash-ref out 'wf '()))))
  ;; Diagnostic model keys must be unique (diag stems + index, and input names).
  (unique! "diag" "diagnostic key" (sig-model-keys result))
  (check-rows! result (hash-ref spec 'transitions #f))
  result)

(define (array where x)
  (unless (list? x) (fail "shape" "~a must be an array" where))
  x)

(define (check-rows! s rows)
  (unless (list? rows) (fail "row" "transitions must be an array"))
  (define arity (sig-row-arity s))
  (for ([row rows] [i (in-naturals)])
    (unless (and (list? row) (= (length row) arity))
      (fail "row" "transition ~a must have ~a columns [name, guard, ~a, contract, effects]"
            i arity (string-join (sig-state-names s) ", ")))
    (unless (string? (sig-row-name s row))
      (fail "row" "transition ~a name must be a string" i)))
  ;; A typed selector's codes 0..k-1 are the rows in order (G2-DESIGN §2.1).
  (define t (sig-port-type (sig-selector s)))
  (when t
    (define u (check-type (sig-types s) "signature.selector.type" t))
    (define syms (if (hash-has-key? u 'enum) (map car (hash-ref u 'enum)) (hash-ref u 'enum_open)))
    (unless (equal? syms (map car rows))
      (fail "enum" "signature.selector enum ~s must list the transitions in row order ~s"
            syms (map car rows)))))

;; ---- Names and sorts -------------------------------------------------------
(define (sig-state-names s) (map sig-field-name (sig-fields s)))
(define (sig-input-names s) (map sig-port-name (sig-inputs s)))
(define (sig-names s)
  (append (sig-state-names s) (list (sig-port-name (sig-selector s))) (sig-input-names s)))
;; 'array for state fields, 'int for the selector, inputs and O/E words (these
;; are bound only where output.wf is evaluated, kir-verify), #f otherwise.
(define (sig-sort s name)
  (cond [(member name (sig-state-names s)) 'array]
        [(member name (cons (sig-port-name (sig-selector s)) (append (sig-input-names s) (map sig-port-name (sig-tail s))))) 'int]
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
;; inputs. Out: state (the same words at the same offsets), then the tag, then
;; the O and E words (G2-16), none when undeclared.
(define (state-words s)
  (for*/list ([f (sig-fields s)] [i (in-range (sig-field-len f))]) (list (sig-field-name f) i)))
(define (sig-in-words s)
  (append (state-words s) (list (list (sig-port-name (sig-selector s)) #f))
          (for/list ([p (sig-inputs s)]) (list (sig-port-name p) #f))))
(define (sig-out-words s)
  (append (state-words s) (list (list #f #f)) (for/list ([p (sig-tail s)]) (list (sig-port-name p) #f))))
;; The words after the tag: O then E (sig-port), each row's expressions for them
;; (after its effects column), and their reject values.
(define (sig-tail s) (append (sig-outputs s) (sig-slots s)))
(define (sig-row-outs s row) (drop row (+ 4 (length (sig-fields s)))))
(define (sig-tail-rejects s)
  (for/list ([p (sig-tail s)])
    (hash-ref (sig-reject-values s) (string->symbol (sig-port-name p)) (sig-port-min p))))

;; ---- Named state columns of a positional row -------------------------------
(define (sig-row-arity s) (+ 4 (length (sig-fields s)) (length (sig-outputs s)) (length (sig-slots s))))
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
  (check-equal? (map sig-field-delta (sig-fields s)) '("qty" #f))
  (check-equal? (sig-contracts s) (hasheq 'keep 0 'grow 1 'shrink -1))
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
  ;; Per-field len (G2-13; G2-DESIGN §2.1): 1..1024, and fields may differ.
  ;; Until G2-13 all fields shared state[0].len and len was 1..64 (G1 frame
  ;; shape); those two rejections became these acceptances by design.
  (define mixed (parse-signature (spec (state-set 1 'len 3))))
  (check-equal? (map sig-field-len (sig-fields mixed)) '(2 3))
  (check-equal? (sig-in-words mixed)
                '(("xs" 0) ("xs" 1) ("ys" 0) ("ys" 1) ("ys" 2) ("op" #f) ("src" #f) ("qty" #f)))
  (check-equal? (sig-diag-keys (parse-signature (spec (state-set 0 'len 3)))) '("x0" "x1" "x2" "y0" "y1"))
  ;; len in 1..1024, an integer.
  (rejects "len" (parse-signature (spec (state-set 0 'len 0))))
  (rejects "len" (parse-signature (spec (state-set 0 'len 1025))))
  (rejects "len" (parse-signature (spec (state-set 1 'len 1025))))
  (rejects "len" (parse-signature (spec (state-set 0 'len "2"))))
  (rejects "len" (parse-signature (spec (state-set 1 'len 2.0))))
  (rejects "len" (parse-signature (spec (hash-set base-sig 'state
                                                  (list (field "xs" "x" (hasheq 'len 1025 'conserved (hasheq 'delta "qty")))
                                                        (field "ys" "y" (hasheq 'len 1025)))))))
  (check-equal? (map sig-field-len (sig-fields (parse-signature
                                                (spec (hash-set base-sig 'state
                                                                (list (field "xs" "x" (hasheq 'len 1024 'conserved (hasheq 'delta "qty")))
                                                                      (field "ys" "y" (hasheq 'len 64))))))))
                '(1024 64))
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
  ;; Contracts: the table and conserved keys are shaped here; their rules are
  ;; kir-contracts.rkt's (its tests hold the "contract" rejections, G2-37).
  (rejects "shape" (parse-signature (spec (state-set 0 'conserved #f))))
  (rejects "shape" (parse-signature (spec (sig-set '(contracts) 1))))
  (rejects "name" (parse-signature (spec (state-set 0 'conserved (hasheq 'delta "Qty")))))
  ;; Rows must be an array of signature-sized rows with string names.
  (rejects "row" (parse-signature (hash-remove (spec) 'transitions)))
  (rejects "row" (parse-signature (spec #:rows (list (list 7 #t "xs" "ys" "keep" '())))))

  ;; ---- G2-13: the type language ----
  ;; A G1 spec has empty G2 slots: no types, outputs, ports or assumes, untyped
  ;; fields and ports, so its sig equals the G1 parse slot for slot.
  (check-equal? s (sig (list (sig-field "xs" 2 0 7 "x" "qty" #f) (sig-field "ys" 2 0 1 "y" #f #f))
                       (sig-port "op" int64-min int64-max #f)
                       (list (sig-port "src" int64-min int64-max #f) (sig-port "qty" int64-min int64-max #f))
                       -1 (hasheq 'keep 0 'grow 1 'shrink -1) (hasheq) '() (hasheq) '() '() '() '() '()))
  (define u8 (hasheq 'int (hasheq 'bits 8 'signed #f)))
  (define tys (hasheq 'Cell (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 7)
                      'Small (hasheq 'newtype "Small" 'of "Cell")
                      'Flag (hasheq 'bool (hasheq 'storage "tinyint01") 'wire "json_bool")
                      'Mode (hasheq 'enum '(("on" "On" "on") ("off" "Off" "off")) 'storage "mysql_enum")
                      'Code (hasheq 'enum '(("a" 1) ("b" 0) ("c" -1)) 'storage "int")
                      'Ops (hasheq 'enum_open '("inc" "nop"))
                      'Name (hasheq 'text (hasheq 'len 10))
                      'Row (hasheq 'record (list (list "k" "Cell" "always") (list "m" (hasheq 'option "Mode") "nullable")))))
  (define (tspec t-state #:types [types tys] #:sel [sel (hasheq 'name "op" 'type "Ops")] #:sig [extra (hasheq)]
                 #:rows [rows base-rows])
    (define st (list (hasheq 'name "xs" 'len 2 'diag "x" 'type t-state 'conserved (hasheq 'delta "qty"))
                     (field "ys" "y" (hasheq 'max 1))))
    (hash-set (spec (for/fold ([b (hash-set* base-sig 'state st 'selector sel)]) ([(k v) (in-hash extra)])
                      (hash-set b k v))
                    #:rows rows)
              'types types))
  (define ts (parse-signature (tspec "Cell")))
  ;; Single-word types erase to the bounds the G1 consumers read.
  (check-equal? (sig-cell-bounds ts) (sig-cell-bounds s))
  (check-equal? (sig-in-words ts) (sig-in-words s))
  (check-equal? (sig-field-type (car (sig-fields ts))) "Cell")
  (check-equal? (sig-port-type (sig-selector ts)) "Ops")
  (check-equal? (map (lambda (t) (let ([f (car (sig-fields (parse-signature (tspec t))))])
                                   (list (sig-field-min f) (sig-field-max f))))
                     (list "Small" "Flag" "Mode" "Code" u8 (hasheq 'int (hasheq 'bits 64 'signed #f))
                           (hasheq 'int (hasheq 'bits 16 'signed #t) 'max 5)))
                `((0 7) (0 1) (0 1) (0 2) (0 255) (0 ,int64-max) (-32768 5)))
  (check-equal? (sig-port-max (car (sig-inputs (parse-signature
                                                (tspec "Cell" #:sig (hasheq 'input (list (hasheq 'name "src" 'type "Flag")
                                                                                         (hasheq 'name "qty"))))))))
                1)
  ;; A closed enum selector has codes 0..k-1; enum_open keeps the int64 domain.
  (define esel (parse-signature (tspec "Cell" #:types (hash-set tys 'Ops (hasheq 'enum '(("inc" "i") ("nop" "n")) 'storage "string")))))
  (check-equal? (list (sig-port-min (sig-selector esel)) (sig-port-max (sig-selector esel))) '(0 1))
  (check-equal? (sig-port-max (sig-selector ts)) int64-max)
  ;; MUST-FAIL (G2-13 row): an unknown type.
  (rejects "type" (parse-signature (tspec "Nope")))
  (rejects "type" (parse-signature (tspec (hasheq 'integer (hasheq 'bits 8)))))
  (rejects "type" (parse-signature (tspec "Cell" #:types (hash-set tys 'Box "Nope"))))
  (rejects "type" (parse-signature (tspec "P" #:types (hash-set* tys 'P "Q" 'Q "P"))))
  (rejects "type" (parse-signature (tspec "Cell" #:types (hash-set* tys 'P (hasheq 'newtype "P" 'of "Q") 'Q "P"))))
  (rejects "type" (parse-signature (tspec "Cell" #:types (hash-set tys 'Box (hasheq 'optional "Cell")))))
  (rejects "type" (parse-signature (tspec "Cell" #:types (hash-set tys 'Box 7))))
  (rejects "type" (parse-signature (tspec (hasheq 'newtype "N" 'of "Flag"))))
  (rejects "type" (parse-signature (tspec "Cell" #:types (hash-set tys 'Cell (hasheq 'int (hasheq 'bits 12 'signed #t))))))
  (rejects "type" (parse-signature (tspec "Cell" #:sel (hasheq 'name "op" 'type "Cell"))))
  (rejects "type" (parse-signature (tspec "Ops")))
  (rejects "shape" (parse-signature (tspec (hasheq 'bool (hasheq 'storage "tinyint01") 'len 3))))
  (rejects "shape" (parse-signature (tspec (hasheq 'int (hasheq 'bits 8 'signed #t) 'bool (hasheq)))))
  (rejects "shape" (parse-signature (spec (state-set 0 'type "Cell"))))
  (rejects "shape" (parse-signature (tspec "Cell" #:sel (hasheq 'name "op" 'type "Ops" 'min 0))))
  (rejects "type" (parse-signature (tspec (hasheq 'bool (hasheq 'storage "tinyint1")))))
  (rejects "type" (parse-signature (tspec (hasheq 'bool (hasheq 'storage "tinyint01") 'wire "true_false"))))
  (rejects "shape" (parse-signature (tspec (hasheq 'bool (hasheq 'storage "tinyint01" 'decode "strict01")))))
  (rejects "range" (parse-signature (tspec (hasheq 'int (hasheq 'bits 8 'signed #f) 'max 256))))
  (rejects "range" (parse-signature (tspec (hasheq 'int (hasheq 'bits 8 'signed #f) 'min -1))))
  ;; Types with no single-word erasure are refused in the signature until G2-15.
  (rejects "erasure" (parse-signature (tspec "Name")))
  (rejects "erasure" (parse-signature (tspec "Row")))
  (rejects "erasure" (parse-signature (tspec (hasheq 'option "Cell"))))
  ;; Their bodies are the elaborator's (G2-15): a record naming an unknown type
  ;; is still refused at any signature use.
  (rejects "erasure" (parse-signature (tspec "Row" #:types (hash-set tys 'Row (hasheq 'record '(("k" "Nope" "always")))))))
  ;; MUST-FAIL (G2-13 row): a `__` name, in a field, port, diag, type or enum symbol.
  (rejects "name" (parse-signature (spec (state-set 1 'name "y__s"))))
  (rejects "name" (parse-signature (spec (sig-set '(selector name) "o__p"))))
  (rejects "name" (parse-signature (spec (state-set 0 'diag "x__"))))
  (rejects "name" (parse-signature (tspec "Cell" #:types (hash-set tys 'Bad__T u8))))
  (rejects "name" (parse-signature (tspec "Cell" #:types (hash-set tys 'Mode (hasheq 'enum '(("o__n" "On")) 'storage "string")))))
  ;; MUST-FAIL (G2-13 row): a bad enum spelling.
  (define (enum-rejects entries [storage "mysql_enum"])
    (rejects "enum" (parse-signature (tspec "Cell" #:types (hash-set tys 'Mode (hasheq 'enum entries 'storage storage))))))
  (enum-rejects '(("on" "On") ("off" "On")))
  (enum-rejects '(("on" "On" "x") ("off" "Off" "x")))
  (enum-rejects '(("on" "On" "on") ("off" "Off")))
  (enum-rejects '(("on" "") ("off" "Off")))
  (enum-rejects '(("on" "On ") ("off" "Off")))
  (enum-rejects '(("on" 1) ("off" "Off")))
  (enum-rejects '(("on" "1") ("off" 0)) "int")
  (enum-rejects '(("on" "On" 1) ("off" "Off" 0)))
  (enum-rejects '(("on" "On") ("off" "Off")) "tinyint")
  (enum-rejects '())
  (rejects "enum" (parse-signature (tspec "Cell" #:types (hash-set tys 'Ops (hasheq 'enum_open '("inc" "inc"))))))
  (rejects "name" (parse-signature (tspec "Cell" #:types (hash-set tys 'Mode (hasheq 'enum '(("On" "On") ("off" "Off")) 'storage "string")))))
  (rejects "enum" (parse-signature (tspec "Cell" #:types (hash-set tys 'Mode (hasheq 'enum '(("on" "On") ("on" "Off")) 'storage "string")))))
  ;; A typed selector's codes are the transitions in row order.
  (rejects "enum" (parse-signature (tspec "Cell" #:types (hash-set tys 'Ops (hasheq 'enum_open '("nop" "inc"))))))
  (rejects "enum" (parse-signature (tspec "Cell" #:types (hash-set tys 'Ops (hasheq 'enum_open '("inc"))))))
  ;; output.fields, reject_values, effects.ports and assumes are parsed. (Until
  ;; G2-16 the word layout failed closed here; G2-16 gives the O words, below.)
  (define orows (for/list ([r base-rows]) (append r (list 1))))
  (define o (parse-signature (tspec "Cell" #:rows orows
                                    #:sig (hasheq 'output (hasheq 'tag (hasheq 'reject -1)
                                                                  'fields (list (hasheq 'name "got" 'type "Flag"))
                                                                  'reject_values (hasheq 'got 0))
                                                  'effects (hasheq 'ports (list (hasheq 'name "clock" 'kind "platform" 'sync "sync")))
                                                  'assumes '("LR-10" "lr-11")))))
  (check-equal? (sig-outputs o) (list (sig-port "got" 0 1 "Flag")))
  (check-equal? (sig-reject-values o) (hasheq 'got 0))
  (check-equal? (map (lambda (h) (hash-ref h 'name)) (sig-ports o)) '("clock"))
  (check-equal? (sig-assumes o) '("LR-10" "lr-11"))
  (check-equal? (sig-cell-bounds o) (sig-cell-bounds ts))
  (check-equal? (sig-in-words o) (sig-in-words ts))
  (check-equal? (sig-out-words o) (append (sig-out-words ts) '(("got" #f))))
  (define (osig out) (parse-signature (tspec "Cell" #:rows orows #:sig (hasheq 'output out))))
  (rejects "range" (osig (hasheq 'tag (hasheq 'reject -1) 'fields (list (hasheq 'name "got" 'type "Flag"))
                                 'reject_values (hasheq 'got 2))))
  (rejects "shape" (osig (hasheq 'tag (hasheq 'reject -1) 'reject_values (hasheq 'got 0))))
  (rejects "name" (osig (hasheq 'tag (hasheq 'reject -1) 'fields (list (hasheq 'name "src")))))
  ;; G2-16: a declared output field needs its column in every row.
  (rejects "row" (parse-signature (tspec "Cell" #:sig (hasheq 'output (hasheq 'tag (hasheq 'reject -1)
                                                                             'fields (list (hasheq 'name "got")))))))
  (rejects "shape" (osig (hasheq 'tag (hasheq 'reject -1) 'fields (hasheq))))
  (define (esig eff) (parse-signature (tspec "Cell" #:sig (hasheq 'effects eff))))
  (rejects "shape" (esig (hasheq 'ports (list (hasheq 'name "clock" 'kind "platform" 'speed 1)))))
  (rejects "shape" (esig (hasheq 'ports (list (hasheq 'name "clock")))))
  (rejects "shape" (esig (hasheq 'ports '() 'bus 1)))
  (rejects "name" (esig (hasheq 'ports (list (hasheq 'name "c__k" 'kind "platform")))))
  (rejects "name" (esig (hasheq 'ports (list (hasheq 'name "ck" 'kind "platform") (hasheq 'name "ck" 'kind "append")))))
  (rejects "name" (parse-signature (tspec "Cell" #:sig (hasheq 'assumes '("LR 10")))))
  (rejects "name" (parse-signature (tspec "Cell" #:sig (hasheq 'assumes '("LR-10" "LR-10")))))
  (rejects "shape" (parse-signature (tspec "Cell" #:sig (hasheq 'assumes "LR-10"))))
  ;; Undeclared output fields and ports leave the layout as in G1 (KM-15's invariant).
  (check-equal? (sig-out-words (parse-signature (tspec "Cell" #:sig (hasheq 'effects (hasheq 'ports '())
                                                                            'output (hasheq 'tag (hasheq 'reject -1) 'fields '())))))
                (sig-out-words s))
  ;; Parsing a typed spec is deterministic.
  (check-equal? (parse-signature (tspec "Cell")) ts))

;; ---- G2-15: elaborated leaves and wf ----
(module+ test
  (define leafy
    (hash-set* base-sig
               'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 7 'diag "x" 'conserved (hasheq 'delta "qty"))
                            (hasheq 'name "ys" 'leaf '("hold" "tag") 'len 2 'min 0 'max 1 'diag "y")
                            (hasheq 'name "ys" 'leaf '("hold" "val") 'len 2 'min 0 'max 9 'diag "y"))
               'input (list (hasheq 'name "src") (hasheq 'name "qty") (hasheq 'name "who" 'leaf '("key") 'min 0))
               'wf (list '("if" ("=" ("get" "ys__hold__tag" 0) 1) #t ("=" ("get" "ys__hold__val" 0) 0)))))
  (define lrows (list (list "inc" #t "xs" "ys__hold__tag" "ys__hold__val" "grow" '())))
  (define ls (parse-signature (spec leafy #:rows lrows)))
  (check-equal? (sig-state-names ls) '("xs" "ys__hold__tag" "ys__hold__val"))
  (check-equal? (sig-input-names ls) '("src" "qty" "who__key"))
  (check-equal? (sig-diag-keys ls) '("x0" "x1" "y__hold__tag0" "y__hold__tag1" "y__hold__val0" "y__hold__val1"))
  (check-equal? (length (sig-wf ls)) 1)
  (check-equal? (sig-wf s) '())
  ;; Each leaf segment is an identifier without __; leaf names stay unique.
  (define (leaf-set i seg) (hash-set leafy 'state (list-update (hash-ref leafy 'state) i (lambda (h) (hash-set h 'leaf seg)))))
  (rejects "name" (parse-signature (spec (leaf-set 1 '("ho__ld" "tag")) #:rows lrows)))
  (rejects "name" (parse-signature (spec (leaf-set 1 '("Hold")) #:rows lrows)))
  (rejects "name" (parse-signature (spec (leaf-set 1 '("hold" "val")) #:rows lrows)))
  (rejects "shape" (parse-signature (spec (leaf-set 1 "hold") #:rows lrows)))
  (rejects "shape" (parse-signature (spec (hash-set leafy 'wf "w") #:rows lrows))))

;; ---- G2-16: outputs O and effect slots E ----
(module+ test
  (define (oe-sig #:fields [fs (list (hasheq 'name "got" 'min 0 'max 9))] #:rv [rv (hasheq 'got 3)]
                  #:ports [ports (list (hasheq 'name "q" 'kind "enqueue" 'ops (list (hasheq 'op "put" 'max_per_step 1))))]
                  #:slots [slots (list (hasheq 'name "q" 'leaf '("put" "s0" "tag") 'min 0 'max 1)
                                       (hasheq 'name "q" 'leaf '("put" "s0" "val") 'min 0 'max 5))]
                  #:wf [wf '()] #:extra [extra 3])
    (hash-set* base-sig 'output (hasheq 'tag (hasheq 'reject -1) 'fields fs 'reject_values rv 'wf wf)
               'effects (hasheq 'ports ports 'slots slots)))
  (define (oe-rows n) (for/list ([r base-rows]) (append r (for/list ([_ n]) 0))))
  (define oe (parse-signature (spec (oe-sig) #:rows (oe-rows 3))))
  ;; Layout: state, tag, O, then E; the G1 prefix is unchanged.
  (check-equal? (sig-out-words oe) (append (sig-out-words s) '(("got" #f) ("q__put__s0__tag" #f) ("q__put__s0__val" #f))))
  (check-equal? (sig-in-words oe) (sig-in-words s))
  (check-equal? (map sig-port-name (sig-tail oe)) '("got" "q__put__s0__tag" "q__put__s0__val"))
  ;; Reject: the declared reject value, else the word's minimum (c(T): none for a slot).
  (check-equal? (sig-tail-rejects oe) '(3 0 0))
  (check-equal? (sig-tail-rejects (parse-signature (spec (oe-sig #:rv (hasheq)) #:rows (oe-rows 3)))) '(0 0 0))
  (check-equal? (sig-row-arity oe) 9)
  (check-equal? (sig-row-outs oe (car (oe-rows 3))) '(0 0 0))
  (check-equal? (sig-row-effects oe (car (oe-rows 3))) '())
  (check-equal? (map (lambda (x) (sig-sort oe x)) '("got" "q__put__s0__val" "q")) '(int int #f))
  (check-equal? (sig-out-wf (parse-signature (spec (oe-sig #:wf '(("<=" "got" 9))) #:rows (oe-rows 3)))) '(("<=" "got" 9)))
  ;; Undeclared: no tail, G1 arity and layout (KM-15's invariant).
  (check-equal? (list (sig-tail s) (sig-tail-rejects s) (sig-row-arity s) (sig-out-words s))
                (list '() '() 6 '(("xs" 0) ("xs" 1) ("ys" 0) ("ys" 1) (#f #f))))
  ;; Every row gives one expression per O and E word.
  (rejects "row" (parse-signature (spec (oe-sig) #:rows (oe-rows 2))))
  (rejects "row" (parse-signature (spec (oe-sig) #:rows base-rows)))
  ;; Slots exist iff some port op declares max_per_step: not elaborated, or orphaned.
  (rejects "erasure" (parse-signature (spec (oe-sig #:slots '()) #:rows (oe-rows 1))))
  (rejects "erasure" (parse-signature (spec (oe-sig #:ports (list (hasheq 'name "q" 'kind "enqueue" 'ops (list (hasheq 'op "put")))))
                                            #:rows (oe-rows 3))))
  ;; A slot is named after a declared port; names stay unique across the frame.
  (rejects "shape" (parse-signature (spec (oe-sig #:slots (list (hasheq 'name "r" 'leaf '("s0") 'min 0 'max 1)
                                                                (hasheq 'name "q" 'leaf '("s0") 'min 0 'max 1)))
                                          #:rows (oe-rows 3))))
  (rejects "name" (parse-signature (spec (oe-sig #:slots (list (hasheq 'name "q" 'leaf '("s0") 'min 0 'max 1)
                                                               (hasheq 'name "q" 'leaf '("s0") 'min 0 'max 1)))
                                         #:rows (oe-rows 3))))
  (rejects "shape" (parse-signature (spec (hash-set (oe-sig) 'effects (hasheq 'ports '() 'slots '() 'reads '())) #:rows (oe-rows 1))))
  (rejects "shape" (parse-signature (spec (oe-sig #:wf "w") #:rows (oe-rows 3)))))
