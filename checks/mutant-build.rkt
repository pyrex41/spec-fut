#lang rosette
;; TEST-ONLY build helpers for the g1-mutants check (G1-13, G1-DESIGN §11.3/§11.4,
;; Critic S1/S5). Lives under checks/ and is never required by compiler/ (the
;; security review checks both); it is the only place that turns the kir-pe test
;; hooks on, through (submod kir-pe.rkt test-hooks). No environment variable
;; reaches anything here; every mode is an explicit command-line argument.
;;
;;   build <spec.json> <out> [<rules.rkt>]
;;       Unverified build: elaborate every row with the sequent rules (no
;;       obligation is discharged), specialize every row (kir-pe), lower
;;       (lower-c + abi, lower-erl). NO kir-verify, NO translation validation.
;;       Writes kernel.c, kir_abi.h, <module>.erl and <module>.rir like
;;       compile-ledger (no evidence/). Used for M4 (which kir-verify rejects)
;;       and M9, so their downstream catchers can run.
;;   oracle <spec.json> <out> [<rules.rkt>]
;;       checks/oracle.rkt's seed-42 corpus over the unverified clauses (the same
;;       three files). On the unmutated tree, g1-mutants requires both outputs
;;       to equal the real compiler's and the G1-03 oracle goldens.
;;   compile-twice <spec.json> <out1> <out2> <rules.rkt> [--keep-name-counter]
;;       compile-ledger twice in ONE process. With --keep-name-counter the kir-pe
;;       determinism hook skips the per-call name-counter reset, so the second
;;       compile must print differently (the determinism control).
;;   alpha-rename <spec.json> <renamed.json> <map>
;;       Renames every signature name (state, diag, selector, input, contract),
;;       every row name and the module; writes the renamed spec and the "old new"
;;       token map, which also maps the ABI header macros derived from the names
;;       (ABI_<name>_OFF, and _LEN/_MIN/_MAX for state fields; compiler/abi.rkt).
;;   alpha-compare <dir-a> <dir-b> <map>
;;       The file sets must match (file names renamed through the map), and
;;       every artifact but evidence/tv-time.json must match: a .rir residual
;;       byte for byte with NO renaming (its names are positional: w<k>, v<n>,
;;       o<k>), every other artifact byte for byte after renaming each
;;       identifier token of dir-a's copy through the map. Exit 1 otherwise.
;;   shape-spec <1|3|typed|typed-rp|1k2|3k2> <spec.json>
;;       A scratch spec with 1 or 3 state fields and its own guards; `typed`
;;       (G2-15) is a typed spec: record, option (of a record and of a date),
;;       enum, patch, text and time leaves, a text literal and `case`, and
;;       (G2-16) two output fields and two request slots of one port op; `typed-rp`
;;       (G2S-05b) is `typed` restricted to its rows reset and peek (the L1 fixture).
;;   width-spec <n> <v1|v2> <spec.json>
;;       A scratch ledger-shaped spec with n cells (G1-14 width control): the
;;       shipped specs' signature names and rows, with guards regenerated for n
;;       (index bounds 0..n-1, the n-cell deposit overflow chain); v2 adds the
;;       shipped v2's transfer limit (amount <= 100). Module ledger_wide[_v2].
;;       v1t (G2-15): v1 written with types (int and bool fields, an enum_open
;;       selector), which must elaborate to v1's artefacts byte for byte.
;;       v1k2, v2k2 (G2-18): v1 and v2 in the .k2 style of specs/ledger.k2.json
;;       and ledger-v2.k2.json (k2-style below); at n = 4 they equal those files.
;;   shape-spec <1k2|3k2> (G2-18): shape 1 and 3 in the .k2 style.
;;   shape-driver <spec.json> <dir> <rules.rkt>
;;       Writes <dir>/driver.c (includes the generated kir_abi.h for the
;;       flat word frames, a main that calls abi_valid/abi_step on stdin frames), <dir>/corpus-input,
;;       <dir>/corpus-expected (k-valid-state and k-step under D-conc over the
;;       verified clauses) and <dir>/corpus.terms (valid frames, Erlang step).
;;       A typed spec runs as its erased spec; its typed fields and inputs are
;;       drawn as random values of their types, encoded (G2-15).
(require json racket/match racket/list racket/string racket/file
         "../compiler/compiler.rkt"
         (only-in "../compiler/sequent.rkt" term-value expect make-judgment hi)
         (only-in "../compiler/vc-scope.rkt" fresh-vc)
         (only-in "../compiler/kir-verify.rkt" rule-vars rule-sig concrete-tree?)
         "../compiler/kir-sig.rkt" "../compiler/kir-interp.rkt" "../compiler/kir-dom.rkt"
         (only-in "../compiler/kir-pe.rkt" specialize pe-result-step pe-result-valid)
         (submod "../compiler/kir-pe.rkt" test-hooks)
         (only-in "../compiler/residual.rkt" residual->string)
         (only-in "../compiler/lower-erl.rkt" lower-erl)
         (only-in "../compiler/abi.rkt" abi-header-h)
         (only-in "../compiler/kir-rules.rkt" type-layout lay-kind lay-words lay-enc lay-sub some txt))

(current-bitwidth #f)

(define (load-json p) (call-with-input-file p read-json))
(define (load-rules p) (if p (dynamic-require (path->complete-path p) 'rules) '()))
(define (emit dir name body)
  (make-directory* dir)
  (display-to-file body (build-path dir name) #:exists 'replace))

;; ---- Unverified elaboration ---------------------------------------------------
;; kir-verify's elaboration step without its discharges: the same rules (the
;; spec's extra rules, then kir-rules), the same symbolic environment for the
;; rules (rule-vars / rule-sig), the same concrete-tree check. -> clauses for
;; every row, in row order, columns in signature state order.
(define (unverified-clauses spec extra)
  (define s (parse-signature spec))
  (define cells
    (for/list ([f (sig-fields s)])
      (for/list ([i (in-range (sig-field-len f))])
        (constant (string->symbol (format "~a~a" (sig-field-diag f) i)) integer?))))
  (define inputs (for/list ([name (sig-input-names s)]) (constant (string->symbol name) integer?)))
  (define env
    (for/fold ([h (hash)]) ([name (append (sig-state-names s) (sig-input-names s))]
                            [v (append cells inputs)])
      (hash-set h name v)))
  (define derive (make-judgment (append extra kir-rules)))
  (define (elaborate source sort)
    (define ast (term-value (fresh-vc (expect (derive #t source 128) sort))))
    (unless (concrete-tree? ast) (error 'mutant-build "expected a concrete expression tree"))
    ast)
  (parameterize ([rule-vars env] [rule-sig s])
    (for/list ([row (hash-ref spec 'transitions)] [id (in-naturals)])
      (list* id (elaborate (sig-row-guard s row) 'bool)
             (append (for/list ([col (sig-row-columns s row)]) (elaborate (cdr col) 'array))
                     ;; G2-16: the O/E word expressions (none for the ledger).
                     (for/list ([o (sig-row-outs s row)]) (elaborate o 'int)))))))

(define (module-of spec)
  ;; Test-only fallback: the name check-ledger.sh passes as --module for a spec
  ;; without a `module` key (compiler.rkt itself has no default since G2-09).
  (define m (hash-ref spec 'module "ledger_ref"))
  (unless (regexp-match? #px"^[a-z][a-z0-9_]*$" m) (error 'mutant-build "invalid module name"))
  m)

(define (build spec out extra)
  (define s (parse-signature spec))
  (define clauses (unverified-clauses spec extra))
  (define pe (specialize s clauses (map first clauses)))
  (define m (module-of spec))
  (define kernel (lower-kernel-c s (pe-result-step pe) (pe-result-valid pe)))
  (define erl (lower-erl (pe-result-step pe) m))
  (emit out (string-append m ".rir")
        (string-append (residual->string (pe-result-step pe)) (residual->string (pe-result-valid pe))))
  (emit out "kir_abi.h" (abi-header-h s))
  (emit out "kernel.c" kernel)
  (emit out (string-append m ".erl") erl))

;; checks/oracle.rkt's corpus loop, verbatim but for the clauses. G2-18: as there,
;; a typed spec runs as its erased spec and n is the first state field's len.
(define (oracle typed-spec out extra)
  (define spec (elaborate-spec typed-spec))
  (define spec-sig (parse-signature spec))
  (define n (sig-field-len (car (sig-fields spec-sig))))
  (define clauses (unverified-clauses spec extra))
  (define (step b f e from to a)
    (k-step D-conc spec-sig clauses (k-env spec-sig (list b f) e (list from to a))))
  (define (frame xs) (string-join (map number->string xs)))
  (define (tuple xs) (format "{~a}" (string-join (map number->string xs) ",")))
  (make-directory* out)
  (random-seed 42)
  (define-values (inputs results terms)
    (values (open-output-file (build-path out "oracle-input") #:exists 'replace)
            (open-output-file (build-path out "oracle-expected") #:exists 'replace)
            (open-output-file (build-path out "oracle.terms") #:exists 'replace)))
  (define-values (_balance _flags)
   (for/fold ([b (make-list n 0)] [f (make-list n 0)]) ([i (in-range 10000)])
    (define bs b)
    (define fs f)
    (define e (cond [(zero? i) 0] [(= i 1) 1] [(>= i 9980) (random 5)] [else (random 3)]))
    (define from (if (= i 1) 0 (- (random (+ n 2)) 1)))
    (define to (if (zero? i) 0 (- (random (+ n 2)) 1)))
    (define a (cond [(zero? i) hi] [(= i 1) (- hi 50)] [else (- (random 200) 50)]))
    ;; tail: the tag, then any O/E words (G2-16; none for the ledger, so the
    ;; three files are byte-identical to the goldens).
    (match-define (list* nb nf tail) (step bs fs e from to a))
    (fprintf inputs "~a~n" (frame (append bs fs (list e from to a))))
    (fprintf results "~a~n" (frame (append nb nf tail)))
    (fprintf terms "{~a,~a,~a,~a,~a,~a,{~a,~a,~a}}.~n"
             (tuple bs) (tuple fs) e from to a (tuple nb) (tuple nf) (string-join (map number->string tail) ","))
    (values nb nf)))
  (for-each close-output-port (list inputs results terms)))

;; ---- Determinism -------------------------------------------------------------
(define (compile-twice spec out1 out2 extra keep?)
  (parameterize ([keep-name-counter? keep?])
    (compile-ledger spec out1 (module-of spec) extra)
    (compile-ledger spec out2 (module-of spec) extra)))

;; ---- Alpha-rename ------------------------------------------------------------
(define (alpha-rename spec)
  (define sg (hash-ref spec 'signature))
  (define names '())
  (define (note! x) (unless (assoc x names) (set! names (cons (cons x #f) names))))
  (define (port-names p) (note! (hash-ref p 'name)))
  (for ([f (hash-ref sg 'state)])
    (note! (hash-ref f 'name)) (note! (hash-ref f 'diag)))
  (port-names (hash-ref sg 'selector))
  (for-each port-names (hash-ref sg 'input))
  (for ([k (in-list (sort (hash-keys (hash-ref sg 'contracts)) symbol<?))]) (note! (symbol->string k)))
  (for ([row (hash-ref spec 'transitions)]) (note! (first row)))
  (note! (module-of spec))
  (define lower-map
    (for/list ([pr (reverse names)] [k (in-naturals)]) (cons (car pr) (format "zq~a_~a" k (car pr)))))
  ;; (No cond `=>` here: in #lang rosette `=>` is logical implication.)
  (define (rn x) (let ([p (assoc x lower-map)]) (if p (cdr p) (error 'alpha "no new name for ~s" x))))
  ;; The ABI header's per-name macros (compiler/abi.rkt) are single tokens, so
  ;; they are mapped whole.
  (define macro-map
    (append
     (for*/list ([f (hash-ref sg 'state)] [suffix '("OFF" "LEN" "MIN" "MAX")])
       (define n (hash-ref f 'name))
       (cons (format "ABI_~a_~a" n suffix) (format "ABI_~a_~a" (rn n) suffix)))
     (for/list ([p (cons (hash-ref sg 'selector) (hash-ref sg 'input))])
       (define n (hash-ref p 'name))
       (cons (format "ABI_~a_OFF" n) (format "ABI_~a_OFF" (rn n))))))
  (define var-names
    (append (for/list ([f (hash-ref sg 'state)]) (hash-ref f 'name))
            (for/list ([p (hash-ref sg 'input)]) (hash-ref p 'name))))
  ;; K-IR trees: rename every string that is a state or input name.
  (define (rn-tree t)
    (cond [(and (string? t) (member t var-names)) (rn t)]
          [(list? t) (map rn-tree t)]
          [else t]))
  (define (rn-port p) (hash-set p 'name (rn (hash-ref p 'name))))
  (define nfields (length (hash-ref sg 'state)))
  (define new-sig
    (hash-set*
     sg
     'state (for/list ([f (hash-ref sg 'state)])
              (define f1 (hash-set* f 'name (rn (hash-ref f 'name)) 'diag (rn (hash-ref f 'diag))))
              (if (hash-has-key? f 'conserved)
                  (hash-set f1 'conserved (hasheq 'delta (rn (hash-ref (hash-ref f 'conserved) 'delta))))
                  f1))
     'selector (rn-port (hash-ref sg 'selector))
     'input (map rn-port (hash-ref sg 'input))
     'contracts (for/hasheq ([(k v) (in-hash (hash-ref sg 'contracts))])
                  (values (string->symbol (rn (symbol->string k))) v))))
  (define new-rows
    (for/list ([row (hash-ref spec 'transitions)])
      ;; [name guard col_1 .. col_k contract effects]
      (append (list (rn (first row)) (rn-tree (second row)))
              (map rn-tree (take (drop row 2) nfields))
              (list (rn (list-ref row (+ 2 nfields))) (list-ref row (+ 3 nfields))))))
  (values (hash-set* spec 'signature new-sig 'transitions new-rows 'module (rn (module-of spec)))
          (append lower-map macro-map)))

(define (read-map p)
  (for/hash ([line (file->lines p)] #:unless (string=? line ""))
    (match (string-split line) [(list a b) (values a b)])))

;; Renames every maximal [A-Za-z0-9_] run that is a key of the map.
(define (rename-tokens text m)
  (regexp-replace* #px"[A-Za-z0-9_]+" text (lambda (tok) (hash-ref m tok tok))))

(define (artifacts dir)
  (sort (for/list ([p (in-directory dir)]
                   #:when (file-exists? p)
                   #:unless (equal? (path->string (find-relative-path dir p)) "evidence/tv-time.json"))
          (path->string (find-relative-path dir p)))
        string<?))

(define (alpha-compare a b m)
  (define fa (artifacts a))
  (define fb (artifacts b))
  (define renamed (for/list ([f fa]) (rename-tokens f m)))
  (define problems
    (append
     (if (equal? (sort renamed string<?) fb) '()
         (list (format "file sets differ: ~s (renamed) vs ~s" renamed fb)))
     (for/list ([f fa] [g renamed]
                #:when (member g fb)
                #:unless (let ([x (file->string (build-path a f))] [y (file->string (build-path b g))])
                           (if (regexp-match? #rx"[.]rir$" f)
                               (string=? x y)
                               (string=? (rename-tokens x m) y))))
       (format "~a vs ~a differ~a" f g (if (regexp-match? #rx"[.]rir$" f) "" " after renaming")))))
  (for ([p problems]) (eprintf "alpha-compare: ~a\n" p))
  (when (null? fa) (eprintf "alpha-compare: no artifacts in ~a\n" a))
  (if (and (null? problems) (pair? fa))
      (printf "alpha-compare: PASS ~a artifacts equal modulo renaming\n" (length fa))
      (exit 1)))

;; ---- Shape variants -----------------------------------------------------------
(define effects '(("begin" "tx") ("journal-append" "tx") ("journal-sync" "tx") ("commit" "tx")))

(define (shape-spec k)
  (match k
    [1
     (define in-slot '(("<=" 0 "slot") ("<=" "slot" 2)))
     (hasheq
      'accounts 3 'module "shape_one"
      'signature
      (hasheq 'state (list (hasheq 'name "lv" 'len 3 'min 0 'max 1000 'diag "lvd"
                                   'conserved (hasheq 'delta "qty")))
              'selector (hasheq 'name "op")
              'input (list (hasheq 'name "slot") (hasheq 'name "qty"))
              'output (hasheq 'tag (hasheq 'reject -5))
              'contracts (hasheq 'keep 0 'fill 1 'drain -1))
      'transitions
      (list (list "fill" `("and" ,@in-slot (">" "qty" 0) ("<=" "qty" ("-" 1000 ("get" "lv" "slot"))))
                  '("set" "lv" "slot" ("+" ("get" "lv" "slot") "qty")) "fill" effects)
            (list "drain" `("and" ,@in-slot (">" "qty" 0) ("<=" "qty" ("get" "lv" "slot")))
                  '("set" "lv" "slot" ("-" ("get" "lv" "slot") "qty")) "drain" effects)
            (list "touch" `("and" ,@in-slot) "lv" "keep" effects)))]
    [3
     (define in-idx '(("<=" 0 "idx") ("<=" "idx" 1)))
     (define open '("=" ("get" "locked" "idx") 0))
     (define room '("<=" ("get" "hits" "idx") 99))
     (define bump '("set" "hits" "idx" ("+" ("get" "hits" "idx") 1)))
     (hasheq
      'accounts 2 'module "shape_three"
      'signature
      (hasheq 'state (list (hasheq 'name "stock" 'len 2 'min 0 'max 500 'diag "st"
                                   'conserved (hasheq 'delta "n"))
                           (hasheq 'name "locked" 'len 2 'min 0 'max 1 'diag "lk")
                           (hasheq 'name "hits" 'len 2 'min 0 'max 100 'diag "ht"))
              'selector (hasheq 'name "cmd")
              'input (list (hasheq 'name "idx") (hasheq 'name "n"))
              'output (hasheq 'tag (hasheq 'reject -1))
              'contracts (hasheq 'same 0 'put 1 'take -1))
      'transitions
      (list (list "put" `("and" ,@in-idx ,open (">" "n" 0) ("<=" "n" ("-" 500 ("get" "stock" "idx"))) ,room)
                  '("set" "stock" "idx" ("+" ("get" "stock" "idx") "n")) "locked" bump "put" effects)
            (list "take" `("and" ,@in-idx ,open (">" "n" 0) ("<=" "n" ("get" "stock" "idx")) ,room)
                  '("set" "stock" "idx" ("-" ("get" "stock" "idx") "n")) "locked" bump "take" effects)
            (list "lock" `("and" ,@in-idx) "stock" '("set" "locked" "idx" 1) "hits" "same" effects)
            (list "reset" `("and" ,@in-idx ("=" ("get" "locked" "idx") 1))
                  "stock" '("set" "locked" "idx" 0) '("set" "hits" "idx" 0) "same" effects)))]
    ["typed" typed-shape-spec]
    ["typed-rp" typed-rp-spec]
    ["1k2" (k2-style (shape-spec 1) (quote Ops))]
    ["3k2" (k2-style (shape-spec 3) (quote Ops))]
    [_ (error 'mutant-build "shape-spec takes 1, 3, typed, typed-rp, 1k2 or 3k2, got ~s" k)]))

;; G2-18 (G2-DESIGN §9): the .k2 style. No top-level `accounts` (per-field len
;; only); a `types` table: each state field's min/max becomes a named int type
;; (0..1 as int{8, unsigned}, else int{64, signed}) and the selector an
;; enum_open over the transition names in row order. Rows, inputs, output,
;; contracts and module are unchanged. field-types: the type name per state
;; field (default: the field name, capitalized).
(define (k2-style spec sel-type [field-types #f])
  (define sg (hash-ref spec 'signature))
  (define fields (hash-ref sg 'state))
  (define names (or field-types (for/list ([f fields]) (string-titlecase (hash-ref f 'name)))))
  (define (int-type f)
    (define lo (hash-ref f 'min)) (define hi (hash-ref f 'max))
    (hasheq 'int (if (and (>= lo 0) (<= hi 1)) (hasheq 'bits 8 'signed #f) (hasheq 'bits 64 'signed #t)) 'min lo 'max hi))
  (hash-set* (hash-remove spec 'accounts)
             'types (for/fold ([h (hasheq sel-type (hasheq 'enum_open (map car (hash-ref spec 'transitions))))])
                              ([f fields] [t names])
                      (hash-set h (string->symbol t) (int-type f)))
             'signature (hash-set* sg
                                   'state (for/list ([f fields] [t names])
                                            (hash-set (hash-remove (hash-remove f 'min) 'max) 'type t))
                                   'selector (hash-set (hash-ref sg 'selector) 'type (symbol->string sel-type)))))

;; G2-15: the typed shape variant. G2S-07 (the K-IR emit-token <-> request-slot link, effect-sig's
;; slot-link): a row whose jobs.put slots can be some carries its (emit jobs put in_tx) tokens.
(define effects-jobs (append effects '(("sql-begin" "s") ("emit" "jobs" "put" "in_tx") ("emit" "jobs" "put" "in_tx") ("sql-commit" "s"))))
(define typed-shape-spec
  (let* ([slot '("get" "slots" "idx")]
         [mode `("field" ,slot "mode")])
    (hasheq
     'module "shape_typed"
     'types (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
                    'Mode (hasheq 'enum '(("idle" "I") ("busy" "B") ("done" "D")) 'storage "string")
                    'Slot (hasheq 'record (list '("mode" "Mode" "always") '("qty" "Qty" "always")
                                                (list "hold" (hasheq 'option "Qty") "nullable")))
                    'Inner (hasheq 'record '(("x" "Qty" "always") ("m" "Mode" "always")))
                    'Name (hasheq 'text (hasheq 'len 8 'unit "char" 'charset "utf8mb3" 'collation "utf8mb3_general_ci"))
                    'Day (hasheq 'date (hasheq))
                    'When (hasheq 'datetime (hasheq 'fsp 0))
                    'Stamp (hasheq 'timestamp (hasheq 'fsp 0))
                    'QtyPatch (hasheq 'patch "Qty")
                    'Ops (hasheq 'enum_open '("put" "hold" "reset" "peek")))
     'signature
     (hasheq 'state (list (hasheq 'name "slots" 'len 2 'diag "sl" 'type "Slot")
                          (hasheq 'name "seen" 'len 2 'diag "sn" 'type (hasheq 'option "Day"))
                          (hasheq 'name "extra" 'len 2 'diag "ex" 'type (hasheq 'option "Inner"))
                          (hasheq 'name "last" 'len 1 'diag "ls" 'type "Stamp"))
             'selector (hasheq 'name "op" 'type "Ops")
             'input (list (hasheq 'name "idx" 'min 0 'max 1) (hasheq 'name "qty" 'type "QtyPatch")
                          (hasheq 'name "who" 'type "Name") (hasheq 'name "day" 'type "Day")
                          (hasheq 'name "at" 'type "When") (hasheq 'name "now" 'type "Stamp"))
             ;; G2-16: an option output, a one-word output with a reject value, and
             ;; two request slots of option(Inner); O and E words go through C and Erlang.
             'output (hasheq 'tag (hasheq 'reject -1)
                             'fields (list (hasheq 'name "got" 'type (hasheq 'option "Qty")) (hasheq 'name "cnt" 'type "Qty"))
                             'reject_values (hasheq 'cnt 3))
             'effects (hasheq 'ports (list (hasheq 'name "jobs" 'kind "enqueue" 'sync "async"
                                                   'ops (list (hasheq 'op "put" 'in "Inner" 'out "Qty" 'max_per_step 2))
                                                   'phase '("in_tx") 'failure (hasheq 'policy "swallow") 'dry_run "execute" 'scope_key "tenant" 'delivery "at_least_once" 'model "delayed_fifo" 'verify "forall_valuations")))
             'contracts (hasheq 'keep 0))
     'transitions
     (list (list "put" `("and" ("=" ,mode ("enum" "Mode" "idle")) ("=" ("patch_tag" "qty") 2))
                 `("set" "slots" "idx" ("record" "Slot" ("enum" "Mode" "busy") ("patch_or" "qty" 0) ("none")))
                 '("set" "seen" "idx" ("some" "day"))
                 '("set" "extra" "idx" ("some" ("record" "Inner" ("patch_or" "qty" 0) ("enum" "Mode" "busy"))))
                 '("set" "last" 0 "now") "keep" effects-jobs
                 '("some" ("patch_or" "qty" 0)) '("patch_or" "qty" 0)
                 '(("some" ("record" "Inner" ("patch_or" "qty" 0) ("enum" "Mode" "busy")))))
           (list "hold" `("and" ("=" ,mode ("enum" "Mode" "busy")) ("=" "who" ("lit" "Name" "admin")) ("<=" ("lit" "When" "2000-01-01 00:00:00") "at"))
                 `("set" "slots" "idx" ("record" "Slot" ("enum" "Mode" "done") ("field" ,slot "qty") ("some" ("field" ,slot "qty"))))
                 "seen" "extra" "last" "keep" effects
                 `("field" ,slot "hold") `("field" ,slot "qty") '())
           (list "reset" `("case" ,mode ("done" #t) ("else" #f))
                 `("set" "slots" "idx" ("record" "Slot" ("enum" "Mode" "idle") 0 ("none")))
                 '("set" "seen" "idx" ("none")) '("set" "extra" "idx" ("none")) "last" "keep" effects-jobs
                 '("none") 0 '(("none") ("some" ("record" "Inner" 0 ("enum" "Mode" "idle")))))
           (list "peek" `("and" ("!=" ("get" "seen" "idx") ("get" "seen" 0))
                                ("<=" ("get_or" ("field" ,slot "hold") 0) 500)
                                ("case" ("get" "extra" "idx") ("some" #t) ("none" #f)))
                 "slots" "seen" '("set" "extra" "idx" ("none")) "last" "keep" effects-jobs
                 '("none") 1 '(("get" "extra" "idx")))))))

;; G2S-05b step A (RATIFY "Orchestrator ruling: G2S-05's L1 leg"): typed-rp, shape_typed restricted
;; to reset and peek, the L1 fixture; specs/typed-rp.g2s.shen is its DSL spelling and g2s-kx.rkt
;; --suite l1 checks the two are identical (sig, rows and checked clauses, types included). Derived
;; from typed-shape-spec, never re-typed: the put and hold rows go, and with them the inputs qty, who
;; and at and their types QtyPatch, Name and When; the selector's enum_open keeps reset and peek.
;; Two respellings the DSL forces, neither changing a word: every type name is lower-cased (an
;; upper-case Shen symbol is a variable), and idx (an untyped port bounded 0..1) gets the inline type
;; int 64 signed 0..1 (a DSL input names a type); both erase to the same words and bounds.
(define typed-rp-spec
  (let* ([names '(("Qty" . "qty") ("Mode" . "mode") ("Slot" . "slot") ("Inner" . "inner") ("Day" . "day")
                  ("Stamp" . "stamp") ("Ops" . "ops"))]
         [rn (lambda (t) (let walk ([x t])
                           (cond [(string? x) (let ([p (assoc x names)]) (if p (cdr p) x))]
                                 [(list? x) (map walk x)]
                                 [(hash? x) (for/hasheq ([(k v) (in-hash x)]) (values k (walk v)))]
                                 [else x])))]
         [sg (hash-ref typed-shape-spec 'signature)]
         [types (for/hasheq ([(k v) (in-hash (hash-ref typed-shape-spec 'types))]
                             #:unless (memq k '(QtyPatch Name When)))
                  (values (string->symbol (cdr (assoc (symbol->string k) names)))
                          (if (eq? k 'Ops) (hasheq 'enum_open '("reset" "peek")) v)))]
         [inputs (for/list ([h (hash-ref sg 'input)] #:unless (member (hash-ref h 'name) '("qty" "who" "at")))
                   (if (equal? (hash-ref h 'name) "idx")
                       (hasheq 'name "idx" 'type (hasheq 'int (hasheq 'bits 64 'signed #t) 'min 0 'max 1))
                       h))]
         [rows (filter (lambda (r) (member (car r) '("reset" "peek"))) (hash-ref typed-shape-spec 'transitions))])
    (rn (hash-set* typed-shape-spec 'module "shape_typed_rp" 'types types
                   'signature (hash-set sg 'input inputs) 'transitions rows))))

;; ---- Width (G1-14) -------------------------------------------------------------
;; The shipped ledger's signature and rows for n cells, guards regenerated for n.
(define (width-spec n version)
  (match version
    ["v1t" (typed-width-spec n)]
    ["v1k2" (k2-style (untyped-width-spec n "v1") 'Event '("Cell" "Flag"))]
    ["v2k2" (k2-style (untyped-width-spec n "v2") 'Event '("Cell" "Flag"))]
    [_ (untyped-width-spec n version)]))
(define (typed-width-spec n)
  (define sp (untyped-width-spec n "v1"))
  (define sg (hash-ref sp 'signature))
  (define (typed h t) (hash-set (hash-remove (hash-remove h 'min) 'max) 'type t))
  (hash-set* sp
             'types (hasheq 'Cell (hasheq 'int (hasheq 'bits 64 'signed #t) 'min 0)
                            'Flag (hasheq 'bool (hasheq 'storage "tinyint01"))
                            'Events (hasheq 'enum_open '("deposit" "withdraw" "transfer" "freeze")))
             'signature (hash-set* sg 'state (map typed (hash-ref sg 'state) '("Cell" "Flag"))
                                   'selector (hash-set (hash-ref sg 'selector) 'type "Events"))))
(define (untyped-width-spec n version)
  (unless (and (exact-integer? n) (<= 1 n 64)) (error 'mutant-build "width-spec takes n in 1..64, got ~s" n))
  (unless (member version '("v1" "v2")) (error 'mutant-build "width-spec takes v1 or v2, got ~s" version))
  (define (in-range? x) `(("<=" 0 ,x) ("<=" ,x ,(- n 1))))
  (define (b i) `("get" "balances" ,i))
  ;; H - b0 - ... - b(k-1), left-associated (the shipped deposit chain).
  (define (room k) (for/fold ([e hi]) ([i (in-range k)]) `("-" ,e ,(b i))))
  (define deposit-guard
    `("and" ,@(in-range? "to") (">" "amount" 0)
            ,@(for/list ([i (in-range n)]) `("<=" ,(b i) ,(room i)))
            ("<=" "amount" ,(room n))))
  (define open-from '("=" ("get" "frozen" "from") 0))
  (define transfer-guard
    `("and" ,@(in-range? "from") ,@(in-range? "to") ("!=" "from" "to") ,open-from (">" "amount" 0)
            ("<=" "amount" ("get" "balances" "from"))
            ("<=" "amount" ("-" ,hi ("get" "balances" "to")))
            ,@(if (equal? version "v2") '(("<=" "amount" 100)) '())))
  (define fx '(("begin" "tx") ("journal-append" "tx") ("journal-sync" "tx") ("commit" "tx")))
  (hasheq
   'accounts n
   'module (if (equal? version "v2") "ledger_wide_v2" "ledger_wide")
   'signature
   (hasheq 'state (list (hasheq 'name "balances" 'len n 'min 0 'max hi 'diag "balance"
                                'conserved (hasheq 'delta "amount"))
                        (hasheq 'name "frozen" 'len n 'min 0 'max 1 'diag "frozen"))
           'selector (hasheq 'name "event")
           'input (list (hasheq 'name "from") (hasheq 'name "to") (hasheq 'name "amount"))
           'output (hasheq 'tag (hasheq 'reject -1))
           'contracts (hasheq 'preserve 0 'credit 1 'debit -1))
   'transitions
   (list (list "deposit" deposit-guard '("set" "balances" "to" ("+" ("get" "balances" "to") "amount"))
               "frozen" "credit" fx)
         (list "withdraw" `("and" ,@(in-range? "from") ,open-from (">" "amount" 0)
                                  ("<=" "amount" ("get" "balances" "from")))
               '("set" "balances" "from" ("-" ("get" "balances" "from") "amount")) "frozen" "debit" fx)
         (list "transfer" transfer-guard
               '("set" ("set" "balances" "from" ("-" ("get" "balances" "from") "amount"))
                       "to" ("+" ("get" "balances" "to") "amount"))
               "frozen" "preserve" fx)
         (list "freeze" `("and" ,@(in-range? "from")) "balances" '("set" "frozen" "from" 1) "preserve" fx))))

;; The driver is the same text for every signature (G1-14): the frames are the
;; generated kir_abi.h word arrays (compiler/abi.rkt), next to kernel.c
;; in the compile's out directory.
(define (driver-c _s)
  (string-append
   "#include <stdint.h>\n#include <stdio.h>\n"
   "#include \"kir_abi.h\"\n"
   "#include \"kernel.c\"\n"
   "static int word(int64_t *v) {\n  long long x;\n  if (scanf(\"%lld\", &x) != 1) return 0;\n  *v = (int64_t)x;\n  return 1;\n}\n"
   "int main(void) {\n  for (;;) {\n    InputFrame i;\n    OutputFrame o;\n"
   "    if (!word(&i.w[0])) return 0;\n"
   "    for (int k = 1; k < ABI_IN_WORDS; k++)\n      if (!word(&i.w[k])) return 3;\n"
   "    if (!abi_valid(&i)) {\n      puts(\"invalid\");\n      continue;\n    }\n"
   "    abi_step(&i, &o);\n"
   "    for (int k = 0; k < ABI_OUT_WORDS; k++)\n"
   "      printf(\"%lld%s\", (long long)o.w[k], k + 1 < ABI_OUT_WORDS ? \" \" : \"\\n\");\n"
   "  }\n}\n"))

(define (shape-driver spec dir extra)
  (define s (parse-signature (elaborate-spec spec)))
  (define clauses (checked-ledger spec extra))
  (define types (hash-ref spec 'types #f))
  (define fields (sig-fields s))
  (define rows (length (hash-ref spec 'transitions)))
  (define (pick lo hi)
    (match (random 6)
      [0 lo] [1 hi] [2 (min hi (+ lo 1))] [3 (max lo (- hi 1))]
      [_ (+ lo (random (add1 (min 1000 (- hi lo)))))]))
  ;; G2-15: a typed field or input's layout (kir-sig erases int, bool and enum).
  (define (layout-of h)
    (define t (and types (hash-ref h 'type #f)))
    (define l (and t (type-layout types t)))
    (and l (not (memq (lay-kind l) '(int bool enum))) l))
  (define (rand-val l)
    (match (lay-kind l)
      ['enum (list-ref (lay-sub l) (random (length (lay-sub l))))]
      ['text
       (match-define (list _ (list _ cmax) (list _ bmax) _ (list _ cpmax)) (lay-words l))
       (define c (random (add1 cmax)))
       (txt (random 4) c (if (zero? c) 0 (+ c (random (add1 (- bmax c))))) (random (add1 c)) (if (zero? c) 0 (pick 1 cpmax)))]
      ['option (if (zero? (random 3)) 'none (some (rand-val (lay-sub l))))]
      ['patch (match (random 3) [0 'absent] [1 'null] [_ (some (rand-val (lay-sub l)))])]
      ['record (for/list ([f (lay-sub l)]) (rand-val (second f)))]
      [_ (match-define (list (list lo hi)) (lay-words l)) (pick lo hi)]))
  ;; The erased words of n values of h's type, leaf-major (one list per leaf).
  (define (typed-words h n)
    (define l (layout-of h))
    (define cells (for/list ([_ (in-range n)]) ((lay-enc l) (rand-val l))))
    (for/list ([k (in-range (length (lay-words l)))]) (map (lambda (ws) (list-ref ws k)) cells)))
  (define sg (hash-ref spec 'signature))
  (define (typed-frame)
    (define state
      (append* (for/list ([h (hash-ref sg 'state)])
                 (if (layout-of h) (typed-words h (hash-ref h 'len))
                     (let ([f (findf (lambda (f) (equal? (sig-field-name f) (hash-ref h 'name))) fields)])
                       (list (for/list ([_ (in-range (sig-field-len f))]) (pick (sig-field-min f) (sig-field-max f)))))))))
    (define user-inputs
      (append* (for/list ([h (hash-ref sg 'input)])
                 (if (layout-of h) (map car (typed-words h 1))
                     (let ([p (findf (lambda (p) (equal? (sig-port-name p) (hash-ref h 'name))) (sig-inputs s))])
                       (list (pick (sig-port-min p) (sig-port-max p))))))))
    (values state (append user-inputs (for/list ([_ (in-range (- (length (sig-inputs s)) (length user-inputs)))]) (random 4)))))
  (random-seed 7)
  (define lines-in '())
  (define lines-out '())
  (define terms '())
  (for ([k (in-range 2000)])
    (define bad? (zero? (random 10)))
    (define-values (state inputs0)
      (if types (typed-frame)
          (values (for/list ([f fields])
                    (for/list ([i (in-range (sig-field-len f))])
                      (pick (sig-field-min f) (sig-field-max f))))
                  #f)))
    (define state*
      (if bad?
          (let* ([fi (random (length fields))] [f (list-ref fields fi)] [ci (random (sig-field-len f))])
            (list-set state fi (list-set (list-ref state fi) ci
                                         (cond [(not types) (if (zero? (random 2)) (- (sig-field-min f) 1) (+ (sig-field-max f) 1))]
                                               ;; typed: one word off by one, which may break its bounds or wf
                                               [else (+ (list-ref (list-ref state fi) ci) (if (zero? (random 2)) -1 1))]))))
          state))
    (define selector (- (random (+ rows 2)) 1))
    (define inputs (or inputs0 (for/list ([p (sig-inputs s)]) (- (random 12) 2))))
    (define env (k-env s state* selector inputs))
    (define words (append (append* state*) (list selector) inputs))
    (set! lines-in (cons (string-join (map number->string words)) lines-in))
    (cond
      [(not (k-valid-state D-conc s env)) (set! lines-out (cons "invalid" lines-out))]
      [else
       (define r (k-step D-conc s clauses env))
       (define-values (r-cells r-tail) (split-at r (length fields)))
       (set! lines-out (cons (string-join (map number->string (append (append* r-cells) r-tail))) lines-out))
       (define (tup xs) (format "{~a}" (string-join (map number->string xs) ",")))
       (set! terms (cons (format "{[~a],{~a}}."
                                 (string-join (append (map tup state*) (map number->string (cons selector inputs))) ",")
                                 (string-join (append (map tup r-cells) (map number->string r-tail)) ","))
                         terms))]))
  (emit dir "driver.c" (driver-c s))
  (emit dir "corpus-input" (string-append (string-join (reverse lines-in) "\n") "\n"))
  (emit dir "corpus-expected" (string-append (string-join (reverse lines-out) "\n") "\n"))
  (emit dir "corpus.terms" (string-append (string-join (reverse terms) "\n") "\n"))
  (printf "shape-driver: ~a frames (~a valid)\n" (length lines-in) (length terms)))

;; ---- CLI ---------------------------------------------------------------------
(module+ main
  (match (vector->list (current-command-line-arguments))
    [(list "build" spec out) (build (load-json spec) out '())]
    [(list "build" spec out rules) (build (load-json spec) out (load-rules rules))]
    [(list "oracle" spec out) (oracle (load-json spec) out '())]
    [(list "oracle" spec out rules) (oracle (load-json spec) out (load-rules rules))]
    [(list "compile-twice" spec o1 o2 rules) (compile-twice (load-json spec) o1 o2 (load-rules rules) #f)]
    [(list "compile-twice" spec o1 o2 rules "--keep-name-counter")
     (compile-twice (load-json spec) o1 o2 (load-rules rules) #t)]
    [(list "alpha-rename" spec out map-out)
     (define-values (renamed m) (alpha-rename (load-json spec)))
     (call-with-output-file out #:exists 'replace (lambda (o) (write-json renamed o) (newline o)))
     (display-lines-to-file (for/list ([pr m]) (format "~a ~a" (car pr) (cdr pr))) map-out #:exists 'replace)]
    [(list "alpha-compare" a b m) (alpha-compare a b (read-map m))]
    [(list "shape-spec" k out)
     (call-with-output-file out #:exists 'replace
       (lambda (o) (write-json (shape-spec (or (string->number k) k)) o) (newline o)))]
    [(list "shape-driver" spec dir rules) (shape-driver (load-json spec) dir (load-rules rules))]
    [(list "width-spec" n version out)
     (call-with-output-file out #:exists 'replace
       (lambda (o) (write-json (width-spec (string->number n) version) o) (newline o)))]
    [args (eprintf "mutant-build: bad arguments ~s\n" args) (exit 2)]))
