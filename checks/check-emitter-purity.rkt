#lang racket/base
;; Emitter purity check (G1-DESIGN §11.4 as patched by Critic B3 / CRITIC-PATCH 6;
;; introduced at G1-11a, extended at G1-13).
;;
;; Targets: every compiler/ module named lower*.rkt, abi.rkt, residual.rkt,
;; residual-eval.rkt, prims.rkt or kir-*.rkt (the K-IR semantics, the residual
;; semantics, the specializer and the emitters).
;;
;;  1. Denylist. No target may contain a distinctive application token:
;;       NUM_ACCOUNTS AccountArray LedgerState deposit withdraw transfer freeze
;;       balances frozen ledger_ref
;;     Only string literals (including regexp and byte-string literals),
;;     identifiers and keywords are inspected, never comments. Each is split into
;;     runs of [A-Za-z0-9_] and a run must not EQUAL a denied token: so the token
;;     inside a C template string ("... AccountArray balances ...") or inside an
;;     identifier (get-balances) is caught, while short wire names (b, f, e, a, to,
;;     tag) are not substring-banned and "ledger" alone is not denied.
;;     Submodules are inspected too.
;;  1b. Spec-derived denylist (G2-08; G2-DESIGN §8 F1). Every name declared in
;;     any specs/*.json, minus the reserved vocabulary in
;;     checks/purity-reserved-vocab.txt, is denied as well. Declared names:
;;       K-IR specs (a `signature` key): state field names, diag stems, conserved
;;         deltas, the selector and input names, contract names, transition
;;         names and `module`;
;;         G2-18: a top-level `types` table (G2-13): each type name, and the
;;         symbols of an enum or enum_open (inline types in a field, selector or
;;         input `type` too). Only the constructors a shipped K-IR spec uses
;;         (int, bool, newtype, enum, enum_open) are read; any other is an error
;;         until the extraction is extended for it;
;;       Q-IR schema (`tables`, optionally `context`): table and column names, and
;;         each context entry's scope name and `param` (G2-27);
;;       Q-IR queries (`queries`): query names and parameter names;
;;       harness sidecars (`dst`, optionally with `probe`; G2-11, G2-12): each
;;         dst.draws[].word, each {"len": f} modulus field f, the scalar names
;;         in dst.migration_reject (operands, not operators), and the leaf
;;         names (keys) of probe.in and probe.out (not their numbers);
;;       layout specs (only numbers): none.
;;     Any other spec shape, or an unknown top-level key in a K-IR spec, is an
;;     error, so a new kind of spec (G2 types/ports) cannot silently add no
;;     names: the extraction must be extended when it is ratified. The derived
;;     names apply to non-test top-level forms only (a top-level `module+`,
;;     `module*` or `module` named `test` is skipped; test-hooks are not); a
;;     derived name shorter than 4 characters applies to emitters (lower*.rkt,
;;     abi.rkt) only. The fixed tokens of rule 1 still apply everywhere.
;;  2. Imports. The emitters (lower*.rkt and abi.rkt) may require, at module
;;     level, only residual.rkt, kir-sig.rkt and lower.rkt (the shared walker)
;;     plus collection libraries (no string module path other than those three,
;;     no `file`/`lib`/`planet`/`submod` paths, no dynamic-require anywhere).
;;     G1-DESIGN §8 names residual.rkt and kir-sig.rkt; lower.rkt is the shared
;;     walker that section also defines. Requires inside submodules (tests) are
;;     not module imports and are not restricted.
;;  3. Loaded imports (G1-13, G1-DESIGN §11.4 `module->imports`). Each emitter is
;;     declared in a fresh namespace and its module->imports (every phase,
;;     submodules excluded) resolved: an import inside the compiler directory
;;     must be one of the three allowed modules, and an import elsewhere in the
;;     source tree (checks/, specs/, ...) is refused. The transitive closure of
;;     the emitters' imports inside the compiler directory must stay within
;;     closure-allowed (the emitters, their three allowed modules, and what
;;     residual.rkt and kir-sig.rkt themselves need), so no emitter reaches the
;;     interpreter, the specializer, the verifier or the domains by any path.
;;     Since G2-03 that is diagnostics.rkt only: sequent.rkt, vc-scope.rkt and
;;     the residual semantics (residual-eval.rkt, prims.rkt) are outside it.
;;
;; Fails closed: each of lower.rkt, lower-c.rkt, abi.rkt, residual.rkt,
;; residual-eval.rkt and prims.rkt must exist (a fileset omission must not make
;; the check vacuous), and an unreadable or empty target is an error. Likewise
;; each of required-specs must exist in the specs directory, the reserved
;; vocabulary must exist and be non-empty, and an unreadable or unrecognized
;; spec is an error.
;;
;; Usage: racket checks/check-emitter-purity.rkt [compiler-dir [specs-dir]]
;; (specs-dir defaults to the specs/ directory next to this script's checks/).
(require racket/list racket/match racket/port racket/string racket/file racket/path racket/runtime-path
         json (only-in syntax/modresolve resolve-module-path-index))
(provide denied-tokens purity-string purity-dir (struct-out violation)
         spec-files spec-names-of-file spec-names read-reserved-vocab derived-tokens
         reserved-vocab-path)

(struct violation (file line message) #:transparent)

(define denied-tokens
  '("NUM_ACCOUNTS" "AccountArray" "LedgerState" "deposit" "withdraw" "transfer" "freeze"
    "balances" "frozen" "ledger_ref"))
(define required-targets '("lower.rkt" "lower-c.rkt" "abi.rkt" "residual.rkt" "residual-eval.rkt" "prims.rkt"))
(define required-specs '("ledger.json" "ledger-v2.json" "q-schema.json" "queries.json"))
(define short-name-length 4) ; derived names shorter than this apply to emitters only
(define allowed-emitter-imports '("residual.rkt" "kir-sig.rkt" "lower.rkt"))
(define closure-allowed
  '("lower.rkt" "lower-c.rkt" "lower-erl.rkt" "abi.rkt" "residual.rkt" "kir-sig.rkt"
    "diagnostics.rkt"))

(define (target? name) (regexp-match? #px"^(lower.*|abi|residual(-eval)?|prims|kir-.*)\\.rkt$" name))
(define (emitter? name) (regexp-match? #px"^(lower.*|abi)\\.rkt$" name))

;; Reads every top-level form as syntax with line numbers; a leading #lang line
;; is blanked so line numbers stay true.
(define (read-forms text source)
  (when (regexp-match? #px"^\\s*$" text) (error 'emitter-purity "~a is empty" source))
  (define body (if (regexp-match? #rx"^#lang " text) (regexp-replace #rx"^#lang [^\n]*" text "") text))
  (define in (open-input-string body))
  (port-count-lines! in)
  (parameterize ([read-accept-reader #f] [read-accept-lang #f])
    (let loop ([acc '()])
      (define stx (read-syntax source in))
      (if (eof-object? stx) (reverse acc) (loop (cons stx acc))))))

;; (values text line) for every string-like atom of a syntax tree.
(define (atoms stx)
  (define out '())
  (define (add! s line) (set! out (cons (cons s line) out)))
  (let walk ([x stx] [line #f])
    (define here (or (and (syntax? x) (syntax-line x)) line))
    (define d (if (syntax? x) (syntax-e x) x))
    (cond
      [(pair? d) (walk (car d) here) (walk (cdr d) here)]
      [(vector? d) (for ([e (in-vector d)]) (walk e here))]
      [(box? d) (walk (unbox d) here)]
      [(hash? d) (for ([(k v) (in-hash d)]) (walk k here) (walk v here))]
      [(prefab-struct-key d) (for ([e (cdr (vector->list (struct->vector d)))]) (walk e here))]
      [(string? d) (add! d here)]
      [(symbol? d) (add! (symbol->string d) here)]
      [(keyword? d) (add! (keyword->string d) here)]
      [(bytes? d) (add! (bytes->string/latin-1 d) here)]
      [(or (regexp? d) (byte-regexp? d)) (add! (format "~a" (object-name d)) here)]
      [else (void)]))
  (reverse out))

;; A top-level test submodule: (module+ test ...), (module* test ...), (module test ...).
(define (test-form? f)
  (define d (syntax->datum f))
  (and (pair? d) (memq (car d) '(module+ module* module))
       (pair? (cdr d)) (eq? (cadr d) 'test)))

;; Fixed tokens in every form; derived tokens (spec names) in non-test forms,
;; short ones only in emitters.
(define (denylist-violations file forms [derived '()])
  (define derived-here
    (filter (lambda (t) (or (emitter? file) (>= (string-length t) short-name-length))) derived))
  (for*/list ([f forms]
              [test? (in-value (test-form? f))]
              [a (atoms f)]
              [tok (regexp-match* #px"[A-Za-z0-9_]+" (car a))]
              #:when (or (member tok denied-tokens)
                         (and (not test?) (member tok derived-here))))
    (violation file (cdr a)
               (if (member tok denied-tokens)
                   (format "denied token ~s in ~s" tok (car a))
                   (format "denied token ~s (a spec-declared name) in ~s" tok (car a))))))

;; ---- Spec-derived names (G2-08) -------------------------------------------
(define-runtime-path reserved-vocab-path "purity-reserved-vocab.txt")
(define token-rx #px"^[A-Za-z0-9_]+$")

;; The sorted specs/*.json paths of dir; every required spec must be present.
(define (spec-files dir)
  (unless (directory-exists? dir) (error 'emitter-purity "missing specs directory ~a" dir))
  (define names (sort (for/list ([p (directory-list dir)]
                                 #:when (regexp-match? #rx"[.]json$" (path->string p)))
                        (path->string p))
                      string<?))
  (for ([r required-specs])
    (unless (member r names) (error 'emitter-purity "missing spec ~a in ~a" r dir)))
  (for/list ([n names]) (build-path dir n)))

(define (spec-error file fmt . args)
  (error 'emitter-purity "~a: ~a" file (apply format fmt args)))

(define (need-list file where x)
  (unless (list? x) (spec-error file "~a must be an array" where))
  x)
(define (need-hash file where x)
  (unless (hash? x) (spec-error file "~a must be an object" where))
  x)
(define (need-ref file where h k)
  (unless (hash-has-key? (need-hash file where h) k) (spec-error file "~a has no key ~a" where k))
  (hash-ref h k))

;; The names a spec file declares (see rule 1b), in file order with duplicates.
(define (spec-names-of-file file)
  (define j (with-handlers ([exn:fail? (lambda (e) (spec-error file "unreadable JSON: ~a" (exn-message e)))])
              (call-with-input-file file read-json)))
  (define (nm where x)
    (unless (and (string? x) (regexp-match? token-rx x))
      (spec-error file "~a must be a name of [A-Za-z0-9_] characters, got ~s" where x))
    x)
  (define (number-ish? v) (or (real? v) (and (list? v) (andmap real? v))))
  (unless (hash? j) (spec-error file "a spec must be a JSON object"))
  (define keys (sort (hash-keys j) symbol<?))
  (cond
    [(hash-has-key? j 'signature)
     (for ([k keys] #:unless (memq k '(signature transitions module accounts types)))
       (spec-error file "K-IR spec has top-level key ~a, which the purity check does not know; extend spec-names-of-file" k))
     (define s (need-hash file "signature" (hash-ref j 'signature)))
     ;; G2-18: the names a type declares (rule 1b); a type reference is a name
     ;; already declared as a `types` key, so only inline types add names here.
     (define (type-names where t)
       (cond
         [(string? t) '()]
         [else
          (define h (need-hash file where t))
          (define ctor (for/first ([k '(int bool newtype enum enum_open)] #:when (hash-has-key? h k)) k))
          (case ctor
            [(int bool) '()]
            [(newtype) (cons (nm (format "~a.newtype" where) (hash-ref h 'newtype))
                             (type-names (format "~a.of" where) (need-ref file where h 'of)))]
            [(enum) (for/list ([e (need-list file (format "~a.enum" where) (hash-ref h 'enum))] [i (in-naturals)])
                      (unless (pair? e) (spec-error file "~a.enum[~a] must be a non-empty array" where i))
                      (nm (format "~a.enum[~a]" where i) (car e)))]
            [(enum_open) (for/list ([x (need-list file (format "~a.enum_open" where) (hash-ref h 'enum_open))] [i (in-naturals)])
                           (nm (format "~a.enum_open[~a]" where i) x))]
            [else (spec-error file "~a has a type constructor the purity check does not know (keys ~a); extend spec-names-of-file"
                              where (sort (hash-keys h) symbol<?))])]))
     (define (typed where h) (if (hash-has-key? h 'type) (type-names (format "~a.type" where) (hash-ref h 'type)) '()))
     (define types (need-hash file "types" (hash-ref j 'types (hash))))
     (append
      (append* (for/list ([k (sort (hash-keys types) symbol<?)])
                 (define w (format "types.~a" k))
                 (cons (nm "types key" (symbol->string k)) (type-names w (hash-ref types k)))))
      (append* (for/list ([f (need-list file "signature.state" (need-ref file "signature" s 'state))] [i (in-naturals)])
                 (define w (format "signature.state[~a]" i))
                 (append (list (nm (format "~a.name" w) (need-ref file w f 'name))
                               (nm (format "~a.diag" w) (need-ref file w f 'diag)))
                         (if (hash-has-key? f 'conserved)
                             (list (nm (format "~a.conserved.delta" w)
                                       (need-ref file (format "~a.conserved" w) (hash-ref f 'conserved) 'delta)))
                             '())
                         (typed w f))))
      (let ([sel (need-ref file "signature" s 'selector)])
        (cons (nm "signature.selector.name" (need-ref file "signature.selector" sel 'name))
              (typed "signature.selector" sel)))
      (append* (for/list ([p (need-list file "signature.input" (need-ref file "signature" s 'input))] [i (in-naturals)])
                 (define w (format "signature.input[~a]" i))
                 (cons (nm (format "~a.name" w) (need-ref file w p 'name)) (typed w p))))
      (for/list ([k (sort (hash-keys (need-hash file "signature.contracts" (need-ref file "signature" s 'contracts)))
                          symbol<?)])
        (nm "signature.contracts key" (symbol->string k)))
      (for/list ([r (need-list file "transitions" (need-ref file "spec" j 'transitions))] [i (in-naturals)])
        (unless (pair? r) (spec-error file "transitions[~a] must be a non-empty array" i))
        (nm (format "transitions[~a] name" i) (car r)))
      (if (hash-has-key? j 'module) (list (nm "module" (hash-ref j 'module))) '()))]
    [(or (equal? keys '(tables)) (equal? keys '(context tables)))
     (append
      ;; G2-27: each context entry's scope name and param name (its type and key tag are not names)
      (append* (for/list ([k (sort (hash-keys (need-hash file "context" (hash-ref j 'context (hash)))) symbol<?)])
                 (define w (format "context.~a" k))
                 (list (nm "context key" (symbol->string k))
                       (nm (format "~a.param" w) (need-ref file w (hash-ref (hash-ref j 'context) k) 'param)))))
      (append* (for/list ([t (need-list file "tables" (hash-ref j 'tables))] [i (in-naturals)])
                (define w (format "tables[~a]" i))
                (cons (nm (format "~a.name" w) (need-ref file w t 'name))
                      (for/list ([c (need-list file (format "~a.columns" w) (need-ref file w t 'columns))]
                                 [k (in-naturals)])
                        (define wc (format "~a.columns[~a]" w k))
                        (nm (format "~a.name" wc) (need-ref file wc c 'name)))))))]
    [(equal? keys '(queries))
     (append* (for/list ([q (need-list file "queries" (hash-ref j 'queries))] [i (in-naturals)])
                (define w (format "queries[~a]" i))
                (cons (nm (format "~a.name" w) (need-ref file w q 'name))
                      (for/list ([p (need-list file (format "~a.params" w) (hash-ref (need-hash file w q) 'params '()))]
                                 [k (in-naturals)])
                        (unless (pair? p) (spec-error file "~a.params[~a] must be a non-empty array" w k))
                        (nm (format "~a.params[~a] name" w k) (car p))))))]
    [(or (equal? keys '(dst)) (equal? keys '(dst probe))) ; harness sidecar (G2-11, G2-12)
     (define d (need-hash file "dst" (hash-ref j 'dst)))
     (define probe-names
       (if (hash-has-key? j 'probe)
           (let ([pr (need-hash file "probe" (hash-ref j 'probe))])
             (for ([k (sort (hash-keys pr) symbol<?)] #:unless (memq k '(in out tag)))
               (spec-error file "harness sidecar has probe key ~a, which the purity check does not know; extend spec-names-of-file" k))
             (append* (for/list ([side '(in out)])
                        (define w (format "probe.~a" side))
                        (for/list ([k (sort (hash-keys (need-hash file w (need-ref file "probe" pr side))) symbol<?)])
                          (nm (format "~a key" w) (symbol->string k))))))
           '()))
     (for ([k (sort (hash-keys d) symbol<?)] #:unless (memq k '(draws migration_reject)))
       (spec-error file "harness sidecar has dst key ~a, which the purity check does not know; extend spec-names-of-file" k))
     (append
      (append* (for/list ([r (need-list file "dst.draws" (need-ref file "dst" d 'draws))] [i (in-naturals)])
                 (define w (format "dst.draws[~a]" i))
                 (define m (need-ref file w r 'mod))
                 (cons (nm (format "~a.word" w) (need-ref file w r 'word))
                       (if (hash? m) (list (nm (format "~a.mod.len" w) (need-ref file (format "~a.mod" w) m 'len))) '()))))
      (if (hash-has-key? d 'migration_reject)
          (let walk ([g (hash-ref d 'migration_reject)] [where "dst.migration_reject"])
            (cond [(string? g) (list (nm where g))]
                  [(real? g) '()]
                  [(and (pair? g) (string? (car g)))
                   (append* (for/list ([a (cdr g)] [i (in-naturals 1)]) (walk a (format "~a[~a]" where i))))]
                  [else (spec-error file "~a must be a name, a number or an [operator, operand ...] array" where)]))
          '())
      probe-names)]
    [(and (pair? keys) (for/and ([v (in-hash-values j)]) (number-ish? v))) '()] ; layout: no names
    [else (spec-error file "unrecognized spec shape (top-level keys ~a); extend spec-names-of-file" keys)]))

;; Sorted, de-duplicated names declared across files.
(define (spec-names files)
  (sort (remove-duplicates (append* (map spec-names-of-file files))) string<?))

;; The reserved vocabulary: one token per line; blank lines and lines starting
;; with # are ignored. Fails closed on a missing/empty file, a malformed or
;; duplicate entry, or an entry that is a fixed denied token.
(define (read-reserved-vocab [path reserved-vocab-path])
  (unless (file-exists? path) (error 'emitter-purity "missing reserved vocabulary ~a" path))
  (define words
    (for/list ([l (file->lines path)]
               #:unless (regexp-match? #px"^\\s*(#.*)?$" l))
      (define w (string-trim l))
      (unless (regexp-match? token-rx w)
        (error 'emitter-purity "~a: malformed entry ~s" path l))
      (when (member w denied-tokens)
        (error 'emitter-purity "~a: ~s is a fixed denied token and cannot be reserved" path w))
      w))
  (when (null? words) (error 'emitter-purity "~a is empty" path))
  (cond [(check-duplicates words) => (lambda (d) (error 'emitter-purity "~a: duplicate entry ~s" path d))])
  words)

;; names - reserved - the fixed tokens (those are checked everywhere already).
(define (derived-tokens names reserved)
  (for/list ([n names] #:unless (or (member n reserved) (member n denied-tokens))) n))


;; forms: every top-level form. Requires are restricted at module level only;
;; dynamic-require is refused anywhere, submodules included.
(define (import-violations file forms)
  (append
   (for*/list ([f forms]
               #:when (let ([d (syntax->datum f)]) (and (pair? d) (eq? (car d) 'require)))
               [v (require-violations (syntax->datum f))])
     (violation file (syntax-line f) v))
   (for*/list ([f forms] [a (atoms f)] #:when (equal? (car a) "dynamic-require"))
     (violation file (cdr a) "dynamic-require in an emitter"))))

(define (require-violations d)
  (let walk ([x (cdr d)])
    (cond
      [(string? x) (if (member x allowed-emitter-imports) '()
                       (list (format "emitter requires ~s (allowed: ~a and collection libraries)"
                                     x (string-join allowed-emitter-imports ", "))))]
      [(and (pair? x) (memq (car x) '(file lib planet submod)))
       (list (format "emitter require path ~s is not allowed" x))]
      [(pair? x) (append (walk (car x)) (walk (cdr x)))]
      [else '()])))

;; Checks one module's text; name is its file name (decides emitter rules).
;; derived: the spec-derived denied tokens (rule 1b).
(define (purity-string text name [source name] #:derived [derived '()])
  (define forms (read-forms text source))
  (append (denylist-violations name forms derived)
          (if (emitter? name) (import-violations name forms) '())))

(define (purity-dir dir #:derived [derived '()])
  (unless (directory-exists? dir) (error 'emitter-purity "missing directory ~a" dir))
  (define names (sort (filter target? (map path->string (directory-list dir))) string<?))
  (for ([r required-targets])
    (unless (member r names) (error 'emitter-purity "missing target ~a in ~a" r dir)))
  (values names
          (append* (for/list ([n names])
                     (purity-string (call-with-input-file (build-path dir n) port->string) n
                                    (build-path dir n) #:derived derived)))))

(define (dir-of p) (let-values ([(base _n _d) (split-path p)]) (simplify-path base)))
(define (file-name-of p) (let-values ([(_b n _d) (split-path p)]) (path->string n)))

;; Resolved module names of a file's own imports (every phase), declared in ns: complete paths,
;; or symbols for primitive modules. Submodule references are reduced to their
;; enclosing file.
(define (loaded-imports ns file)
  (parameterize ([current-namespace ns])
    (define mp (list 'file (path->string file)))
    (unless (module-declared? mp #t) (error 'emitter-purity "cannot declare ~a" file))
    (for*/list ([phase+mpis (module->imports mp)] [mpi (cdr phase+mpis)])
      ;; Resolved relative to the importing file, not the current directory.
      (define name (resolve-module-path-index mpi file))
      (cond [(path? name) (simplify-path name)]
            [(and (pair? name) (eq? (car name) 'submod) (path? (cadr name))) (simplify-path (cadr name))]
            [else name]))))

;; -> (values closure violations): closure is the sorted list of compiler-dir
;; module names reachable from the emitters through loaded imports.
(define (import-closure dir)
  (define cdir (path->directory-path (simplify-path (path->complete-path dir))))
  (define root (dir-of cdir))
  (define emitters (sort (filter emitter? (map path->string (directory-list cdir))) string<?))
  (when (null? emitters) (error 'emitter-purity "no emitters in ~a" dir))
  (define ns (make-base-namespace))
  (define (under? p d)
    (define ps (explode-path p))
    (define ds (explode-path d))
    (and (> (length ps) (length ds)) (equal? (take ps (length ds)) ds)))
  (let loop ([todo emitters] [seen '()] [vs '()])
    (match todo
      ['() (values (sort seen string<?) (reverse vs))]
      [(cons n rest)
       #:when (member n seen)
       (loop rest seen vs)]
      [(cons n rest)
       (define imports (loaded-imports ns (build-path cdir n)))
       (define local (for/list ([p imports] #:when (and (path? p) (equal? (dir-of p) cdir))) (file-name-of p)))
       (define here
         (append
          (if (emitter? n)
              (for/list ([m local] #:unless (member m allowed-emitter-imports))
                (violation n #f (format "emitter imports ~a at load time (allowed: ~a)"
                                        m (string-join allowed-emitter-imports ", "))))
              '())
          (for/list ([p imports] #:when (and (path? p) (under? p root) (not (equal? (dir-of p) cdir))))
            (violation n #f (format "imports ~a, outside the compiler directory but inside the source tree" p)))
          (for/list ([m local] #:unless (member m closure-allowed))
            (violation n #f (format "the emitters' import closure reaches ~a" m)))))
       (loop (append rest (filter (lambda (m) (member m closure-allowed)) local))
             (cons n seen) (append (reverse here) vs))])))

(define-runtime-path default-dir "../compiler")
(define-runtime-path default-specs-dir "../specs")
;; Test-only fixture (P2's second half): a K-IR spec declaring a state field `state`.
(define-runtime-path fixture-state-path "purity-fixture-state.json")

(module+ main
  (define-values (dir sdir)
    (match (current-command-line-arguments)
      [(vector) (values default-dir default-specs-dir)]
      [(vector p) (values p default-specs-dir)]
      [(vector p s) (values p s)]
      [_ (eprintf "usage: racket checks/check-emitter-purity.rkt [compiler-dir [specs-dir]]\n") (exit 2)]))
  (define files (spec-files sdir))
  (define snames (spec-names files))
  (define reserved (read-reserved-vocab))
  (define derived (derived-tokens snames reserved))
  (define-values (names vs0) (purity-dir dir #:derived derived))
  (define-values (closure vs1) (import-closure dir))
  (define vs (append vs0 vs1))
  (for ([v vs]) (eprintf "emitter-purity: ~a:~a: ~a\n" (violation-file v) (violation-line v) (violation-message v)))
  (if (null? vs)
      (printf "emitter-purity: PASS ~a modules: ~a; emitter import closure: ~a; denylist: ~a fixed + ~a spec-derived from ~a; reserved spec names not denied: ~a\n"
              (length names) (string-join names " ") (string-join closure " ")
              (length denied-tokens) (length derived)
              (string-join (map file-name-of files) " ")
              (string-join (filter (lambda (n) (member n reserved)) snames) " "))
      (exit 1)))

(module+ test
  (require rackunit)
  ;; The real compiler/ targets are clean, and the required ones were scanned.
  (define-values (names vs) (purity-dir default-dir))
  (check-equal? vs '())
  (for ([r required-targets]) (check-not-false (member r names)))
  (check-not-false (member "kir-interp.rkt" names))
  (check-not-false (member "residual-eval.rkt" names))
  (check-true (target? "residual-eval.rkt"))
  (check-false (emitter? "residual-eval.rkt") "the residual semantics is not an emitter")
  (check-false (target? "not-residual-eval.rkt"))
  (check-false (member "compiler.rkt" names) "the template compiler is not a target until G1-12")

  (define (v-of text [name "lower-c.rkt"]) (purity-string text name))
  (define head "#lang racket/base\n(require racket/list \"residual.rkt\" (only-in \"lower.rkt\" lower-block))\n")
  ;; Clean: short wire names, the word "ledger" and comments are not denied.
  (check-equal? (v-of (string-append head "(define (f) (format \"~a->b[~a] e from to a tag ledger\" 1 2))\n; AccountArray balances in a comment\n")) '())
  ;; A denied token inside a longer C template string (the realistic leak).
  (define leak (v-of (string-append head "(define (f n) (format \"typedef struct { int64_t cells[~a]; } AccountArray;\" n))\n")))
  (check-equal? (map violation-line leak) '(3))
  (check-regexp-match #rx"AccountArray" (violation-message (car leak)))
  ;; Inside an identifier, a keyword, a regexp, a symbol, and in a submodule.
  (check-equal? (length (v-of (string-append head "(define (get-balances x) x)\n"))) 1)
  (check-equal? (length (v-of (string-append head "(define (f #:frozen x) x)\n"))) 1)
  (check-equal? (length (v-of (string-append head "(define r #px\"^deposit$\")\n"))) 1)
  (check-equal? (length (v-of (string-append head "(define r 'ledger_ref)\n"))) 1)
  (check-equal? (length (v-of (string-append head "(module+ test (define NUM_ACCOUNTS 4))\n"))) 1)
  ;; Whole runs only: substrings of a run are not tokens.
  (check-equal? (v-of (string-append head "(define transferable 1) (define freezer 2) (define ledger_refs 3)\n")) '())
  ;; The denylist applies to non-emitter targets too; imports only to emitters.
  (check-equal? (length (v-of "#lang rosette\n(require \"kir-pe.rkt\")\n(define x \"withdraw\")\n" "kir-tv.rkt")) 1)
  (check-equal? (length (v-of "#lang rosette\n(require \"prims.rkt\")\n(define (deposit x) x)\n" "residual-eval.rkt")) 1)
  ;; Imports: a disallowed sibling, a file path, a submod path, dynamic-require.
  (check-equal? (length (v-of "#lang racket/base\n(require \"kir-pe.rkt\")\n")) 1)
  (check-equal? (length (v-of "#lang racket/base\n(require (only-in \"../checks/x.rkt\" y))\n")) 1)
  (check-equal? (length (v-of "#lang racket/base\n(require (file \"/tmp/x.rkt\"))\n")) 1)
  (check-equal? (length (v-of "#lang racket/base\n(require (submod \"kir-pe.rkt\" test-hooks))\n")) 1)
  (check-equal? (length (v-of "#lang racket/base\n(define (f) (dynamic-require 'x 'y))\n")) 1)
  (check-equal? (length (v-of "#lang racket/base\n(module+ test (define (f) (dynamic-require 'x 'y)))\n")) 1)
  (check-equal? (v-of "#lang racket/base\n(module+ test (require \"kir-pe.rkt\"))\n") '()
                "test submodule requires are not module imports")
  (check-equal? (v-of "#lang racket/base\n(require \"kir-pe.rkt\")\n" "kir-tv.rkt") '()
                "import rules apply to emitters only")
  ;; Loaded imports (G1-13): the real emitters' closure stays in closure-allowed
  ;; and contains no interpreter, specializer, verifier or domain module.
  (define-values (closure cvs) (import-closure default-dir))
  (check-equal? cvs '())
  (for ([m '("lower-c.rkt" "lower-erl.rkt" "abi.rkt" "residual.rkt" "kir-sig.rkt")])
    (check-not-false (member m closure)))
  (for ([m '("kir-interp.rkt" "kir-pe.rkt" "kir-dom.rkt" "kir-verify.rkt" "kir-tv.rkt" "prims.rkt"
             "residual-eval.rkt" "sequent.rkt" "vc-scope.rkt")])
    (check-false (member m closure)))
  ;; ... and a loaded-import leak is caught even when hidden from the reader
  ;; (an allowed module that itself requires the specializer), as is a direct
  ;; one and a require into checks/.
  (let ([tmp (make-temporary-directory "purity-closure~a")])
    (define (put dir name text) (call-with-output-file (build-path dir name) (lambda (o) (void (write-string text o)))))
    (make-directory (build-path tmp "compiler"))
    (make-directory (build-path tmp "checks"))
    (define cdir (build-path tmp "compiler"))
    (put cdir "kir-pe.rkt" "#lang racket/base\n(provide z)\n(define z 1)\n")
    (put cdir "residual.rkt" "#lang racket/base\n(require \"kir-pe.rkt\")\n(provide z)\n")
    (put cdir "lower.rkt" "#lang racket/base\n(require \"residual.rkt\")\n")
    (put cdir "abi.rkt" "#lang racket/base\n(require \"kir-pe.rkt\")\n")
    (put (build-path tmp "checks") "x.rkt" "#lang racket/base\n")
    (put cdir "lower-c.rkt" "#lang racket/base\n(require (file \"../checks/x.rkt\"))\n")
    (define-values (_c vs) (import-closure cdir))
    (define msgs (map (lambda (v) (format "~a: ~a" (violation-file v) (violation-message v))) vs))
    (check-not-false (findf (lambda (m) (regexp-match? #rx"^abi.rkt: emitter imports kir-pe.rkt" m)) msgs))
    (check-not-false (findf (lambda (m) (regexp-match? #rx"^residual.rkt: the emitters' import closure reaches kir-pe.rkt" m)) msgs))
    (check-not-false (findf (lambda (m) (regexp-match? #rx"^lower-c.rkt: imports .*checks.*x.rkt" m)) msgs))
    (delete-directory/files tmp))

  ;; ---- Spec-derived denylist (G2-08) ----
  (define specs-dir default-specs-dir)
  (define fixture-state fixture-state-path)
  (define reserved (read-reserved-vocab))
  (define snames (spec-names (spec-files specs-dir)))
  (define derived (derived-tokens snames reserved))
  ;; The harness sidecar declares no name of its own (G2-12: its dst and probe
  ;; names are all ledger.json's), so it leaves the derived list unchanged.
  (check-equal? (spec-names (filter (lambda (f) (not (regexp-match? #rx"harness[.]json$" (path->string f))))
                                    (spec-files specs-dir)))
                snames)
  (check-not-false (findf (lambda (f) (regexp-match? #rx"ledger[.]harness[.]json$" (path->string f)))
                          (spec-files specs-dir)))
  ;; The shipped specs' names, including the Q-IR table name `accounts`, are denied.
  (for ([n '("accounts" "amount" "balance" "credit" "debit" "event" "preserve" "to"
             "ledger_ref_v2" "tenant_id" "transfers" "list_unfrozen_accounts")])
    (check-not-false (member n derived) n))
  ;; Fixed tokens are not repeated; reserved words are not denied.
  (for ([n '("balances" "frozen" "deposit" "from")]) (check-false (member n derived) n))
  (check-false (member "accounts" reserved) "accounts must stay denied")
  (for ([t denied-tokens]) (check-false (member t reserved) t))
  (for ([w '("state" "name" "len" "min" "max" "type" "input" "output" "id" "status" "value")])
    (check-not-false (member w reserved) w))
  ;; The real compiler/ targets are clean under the derived list (acceptance).
  (define-values (names2 vs2) (purity-dir default-dir #:derived derived))
  (check-equal? vs2 '())
  (for ([r required-targets]) (check-not-false (member r names2)))
  ;; A derived name in a non-test form of an emitter (P2's first half) ...
  (define acc (v-of (string-append head "(define purity-control-2 '(\"balances\" \"accounts\"))\n") ))
  (check-equal? (length acc) 1 "without the derived list only the fixed token fires")
  (define (vd text [name "lower-c.rkt"]) (purity-string text name #:derived derived))
  (define acc2 (vd (string-append head "(define purity-control-2 '(\"balances\" \"accounts\"))\n")))
  (check-equal? (map violation-line acc2) '(3 3))
  (check-not-false (findf (lambda (v) (regexp-match? #rx"denied token \"accounts\" \\(a spec-declared name\\)" (violation-message v))) acc2))
  (check-equal? (length (vd (string-append head "(define (get-tenant_id x) x)\n") "abi.rkt")) 1)
  (check-equal? (length (vd "#lang racket/base\n(define amount 1)\n" "kir-interp.rkt")) 1)
  ;; G2-03: the residual semantics is a non-emitter target under the derived
  ;; list too (long names denied, short ones not), and is clean as shipped.
  (check-not-false (member "residual-eval.rkt" names2))
  (check-equal? (length (vd "#lang rosette\n(define (eval-res amount) amount)\n" "residual-eval.rkt")) 2)
  (check-equal? (vd "#lang rosette\n(define (f) (list 'to 'from))\n" "residual-eval.rkt") '())
  ;; ... but not in a test submodule (fixed tokens still are), and short names
  ;; apply to emitters only.
  (check-equal? (vd (string-append head "(module+ test (define x '(accounts 2)))\n")) '())
  (check-equal? (length (vd (string-append head "(module+ test (define x '(accounts 2 balances)))\n"))) 1)
  (check-equal? (length (vd (string-append head "(module+ test-hooks (define x 'accounts))\n"))) 1
                "only a submodule named test is skipped")
  (check-equal? (vd "#lang racket/base\n(define (f) (list 'to 'from))\n" "kir-tv.rkt") '())
  (check-equal? (length (vd (string-append head "(define (f) \"a to b\")\n"))) 1)
  ;; P2's second half: a spec declaring a state field `state` does not trip
  ;; purity, and only because `state` is reserved (kir-sig.rkt reads 'state).
  (define fnames (spec-names (append (spec-files specs-dir) (list fixture-state))))
  (check-not-false (member "state" fnames))
  (define-values (_n3 vs3) (purity-dir default-dir #:derived (derived-tokens fnames reserved)))
  (check-equal? vs3 '())
  (define-values (_n4 vs4) (purity-dir default-dir #:derived (derived-tokens fnames (remove "state" reserved))))
  (check-not-false (findf (lambda (v) (equal? (violation-file v) "kir-sig.rkt")) vs4)
                   "without the reserved entry, `state` trips kir-sig.rkt")
  ;; Spec extraction fails closed.
  (let ([tmp (make-temporary-directory "purity-specs~a")])
    (define (put name text) (call-with-output-file (build-path tmp name) (lambda (o) (void (write-string text o)))))
    (check-exn #rx"missing spec ledger.json" (lambda () (spec-files tmp)))
    (put "a.json" "{\"signature\": {}, \"ports\": []}")
    (check-exn #rx"top-level key ports" (lambda () (spec-names-of-file (build-path tmp "a.json"))))
    ;; G2-18: `types` (G2-13) is read, and fails closed.
    (put "a1.json" "{\"signature\": {}, \"types\": []}")
    (check-exn #rx"types must be an object" (lambda () (spec-names-of-file (build-path tmp "a1.json"))))
    (define (kspec types state-type sel-type)
      (format (string-append "{\"types\": ~a, \"signature\": {\"state\": [{\"name\": \"cells\", \"diag\": \"c\", \"type\": ~a}],"
                             " \"selector\": {\"name\": \"op\", \"type\": ~a}, \"input\": [{\"name\": \"qty\"}],"
                             " \"contracts\": {}}, \"transitions\": [[\"inc\"], [\"nop\"]]}")
              types state-type sel-type))
    (put "a2.json" (kspec "{\"Qty\": {\"int\": {\"bits\": 8, \"signed\": false}, \"max\": 9}, \"Ops\": {\"enum_open\": [\"inc\", \"nop\"]}}"
                          "{\"newtype\": \"Amount\", \"of\": \"Qty\"}" "\"Ops\""))
    (check-equal? (spec-names-of-file (build-path tmp "a2.json"))
                  '("Ops" "inc" "nop" "Qty" "cells" "c" "Amount" "op" "qty" "inc" "nop"))
    (put "a3.json" (kspec "{\"Mode\": {\"enum\": [[\"idle\", \"I\"], [\"busy\", \"B\"]], \"storage\": \"string\"}}"
                          "{\"bool\": {\"storage\": \"tinyint01\"}}" "\"Mode\""))
    (check-equal? (spec-names-of-file (build-path tmp "a3.json")) '("Mode" "idle" "busy" "cells" "c" "op" "qty" "inc" "nop"))
    (put "a4.json" (kspec "{\"Name\": {\"text\": {\"len\": 8}}}" "\"Name\"" "\"Name\""))
    (check-exn #rx"types.Name has a type constructor the purity check does not know" (lambda () (spec-names-of-file (build-path tmp "a4.json"))))
    (put "a5.json" (kspec "{}" "{\"option\": \"Qty\"}" "\"Ops\""))
    (check-exn #rx"signature.state\\[0\\].type has a type constructor" (lambda () (spec-names-of-file (build-path tmp "a5.json"))))
    (put "a6.json" (kspec "{\"Ops\": {\"enum_open\": [\"a-b\"]}}" "\"Ops\"" "\"Ops\""))
    (check-exn #rx"enum_open\\[0\\] must be a name" (lambda () (spec-names-of-file (build-path tmp "a6.json"))))
    (put "a7.json" (kspec "{\"a-b\": {\"int\": {\"bits\": 8, \"signed\": false}}}" "\"a-b\"" "\"Ops\""))
    (check-exn #rx"types key must be a name" (lambda () (spec-names-of-file (build-path tmp "a7.json"))))
    (put "b.json" "{\"widgets\": [{\"name\": \"w\"}]}")
    (check-exn #rx"unrecognized spec shape" (lambda () (spec-names-of-file (build-path tmp "b.json"))))
    (put "c.json" "{\"tables\": [{\"name\": \"a-b\", \"columns\": []}]}")
    (check-exn #rx"must be a name" (lambda () (spec-names-of-file (build-path tmp "c.json"))))
    (put "c2.json" (string-append "{\"context\": {\"project\": {\"param\": \"req_project\", \"type\": \"int\","
                                  " \"tag\": \"project-key\"}}, \"tables\": [{\"name\": \"t\", \"columns\": [{\"name\": \"c\"}]}]}"))
    (check-equal? (spec-names-of-file (build-path tmp "c2.json")) '("project" "req_project" "t" "c"))
    (put "c3.json" "{\"context\": {\"project\": {\"type\": \"int\"}}, \"tables\": []}")
    (check-exn #rx"param" (lambda () (spec-names-of-file (build-path tmp "c3.json"))))
    (put "d.json" "{\"tables\": [")
    (check-exn #rx"unreadable JSON" (lambda () (spec-names-of-file (build-path tmp "d.json"))))
    (put "h.json" (string-append "{\"dst\": {\"draws\": [{\"word\": \"kind\", \"mod\": 4},"
                                 " {\"word\": \"slot\", \"mod\": {\"len\": \"cells\"}, \"add\": -1}],"
                                 " \"migration_reject\": [\"and\", [\"=\", \"kind\", 2], [\">\", \"qty\", 100]]}}"))
    (check-equal? (spec-names-of-file (build-path tmp "h.json")) '("kind" "slot" "cells" "kind" "qty"))
    (put "h5.json" (string-append "{\"dst\": {\"draws\": [{\"word\": \"kind\", \"mod\": 4}]},"
                                  " \"probe\": {\"in\": {\"slot\": 1, \"kind\": 0}, \"out\": {\"cells\": [[1, 7]]}, \"tag\": 0}}"))
    (check-equal? (spec-names-of-file (build-path tmp "h5.json")) '("kind" "kind" "slot" "cells"))
    (put "h6.json" "{\"dst\": {\"draws\": []}, \"probe\": {\"in\": {}, \"out\": {}, \"expect\": 1}}")
    (check-exn #rx"probe key expect" (lambda () (spec-names-of-file (build-path tmp "h6.json"))))
    (put "h7.json" "{\"dst\": {\"draws\": []}, \"probe\": {\"in\": {\"a-b\": 1}, \"out\": {}}}")
    (check-exn #rx"must be a name" (lambda () (spec-names-of-file (build-path tmp "h7.json"))))
    (put "h8.json" "{\"dst\": {\"draws\": []}, \"probe\": {\"in\": {}}}")
    (check-exn #rx"out" (lambda () (spec-names-of-file (build-path tmp "h8.json"))))
    (put "h9.json" "{\"probe\": {\"in\": {}, \"out\": {}}}")
    (check-exn #rx"unrecognized spec shape" (lambda () (spec-names-of-file (build-path tmp "h9.json"))))
    (put "h2.json" "{\"dst\": {\"draws\": [], \"probe\": {}}}")
    (check-exn #rx"dst key probe" (lambda () (spec-names-of-file (build-path tmp "h2.json"))))
    (put "h3.json" "{\"dst\": {\"draws\": [{\"word\": \"a-b\", \"mod\": 4}]}}")
    (check-exn #rx"must be a name" (lambda () (spec-names-of-file (build-path tmp "h3.json"))))
    (put "h4.json" "{\"dst\": {\"draws\": [], \"migration_reject\": [\"=\", true, 1]}}")
    (check-exn #rx"migration_reject\\[1\\] must be a name" (lambda () (spec-names-of-file (build-path tmp "h4.json"))))
    (put "e.json" "{\"minViewport\": 1, \"buttons\": [2, 3]}")
    (check-equal? (spec-names-of-file (build-path tmp "e.json")) '())
    (put "v0.txt" "# only a comment\n\n")
    (check-exn #rx"is empty" (lambda () (read-reserved-vocab (build-path tmp "v0.txt"))))
    (put "v1.txt" "state\nbalances\n")
    (check-exn #rx"fixed denied token" (lambda () (read-reserved-vocab (build-path tmp "v1.txt"))))
    (put "v2.txt" "state\nstate\n")
    (check-exn #rx"duplicate entry" (lambda () (read-reserved-vocab (build-path tmp "v2.txt"))))
    (put "v3.txt" "two words\n")
    (check-exn #rx"malformed entry" (lambda () (read-reserved-vocab (build-path tmp "v3.txt"))))
    (check-exn #rx"missing reserved vocabulary" (lambda () (read-reserved-vocab (build-path tmp "none.txt"))))
    (delete-directory/files tmp))
  (check-exn #rx"missing specs directory" (lambda () (spec-files "/nonexistent/specs")))

  ;; Fail closed.
  (check-exn #rx"is empty" (lambda () (purity-string "  \n" "lower-c.rkt")))
  (check-exn #rx"missing directory" (lambda () (purity-dir "/nonexistent/compiler")))
  (define tmp (make-temporary-directory "purity~a"))
  (call-with-output-file (build-path tmp "lower.rkt") (lambda (o) (void (write-string "#lang racket/base\n" o))))
  (check-exn #rx"missing target lower-c.rkt" (lambda () (purity-dir tmp)))
  (delete-directory/files tmp))
