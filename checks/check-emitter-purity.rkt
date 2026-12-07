#lang racket/base
;; Emitter purity check (G1-DESIGN §11.4 as patched by Critic B3 / CRITIC-PATCH 6;
;; introduced at G1-11a, extended at G1-13).
;;
;; Targets: every compiler/ module named lower*.rkt, abi.rkt, residual.rkt,
;; prims.rkt or kir-*.rkt (the K-IR semantics, specializer and emitters).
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
;;
;; Fails closed: each of lower.rkt, lower-c.rkt, abi.rkt, residual.rkt and
;; prims.rkt must exist (a fileset omission must not make the check vacuous), and
;; an unreadable or empty target is an error.
;;
;; Usage: racket checks/check-emitter-purity.rkt [compiler-dir]
(require racket/list racket/match racket/port racket/string racket/file racket/path racket/runtime-path
         (only-in syntax/modresolve resolve-module-path-index))
(provide denied-tokens purity-string purity-dir (struct-out violation))

(struct violation (file line message) #:transparent)

(define denied-tokens
  '("NUM_ACCOUNTS" "AccountArray" "LedgerState" "deposit" "withdraw" "transfer" "freeze"
    "balances" "frozen" "ledger_ref"))
(define required-targets '("lower.rkt" "lower-c.rkt" "abi.rkt" "residual.rkt" "prims.rkt"))
(define allowed-emitter-imports '("residual.rkt" "kir-sig.rkt" "lower.rkt"))
(define closure-allowed
  '("lower.rkt" "lower-c.rkt" "lower-erl.rkt" "abi.rkt" "residual.rkt" "kir-sig.rkt"
    "sequent.rkt" "diagnostics.rkt" "vc-scope.rkt"))

(define (target? name) (regexp-match? #px"^(lower.*|abi|residual|prims|kir-.*)\\.rkt$" name))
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

(define (denylist-violations file forms)
  (for*/list ([f forms]
              [a (atoms f)]
              [tok (regexp-match* #px"[A-Za-z0-9_]+" (car a))]
              #:when (member tok denied-tokens))
    (violation file (cdr a) (format "denied token ~s in ~s" tok (car a)))))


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
(define (purity-string text name [source name])
  (define forms (read-forms text source))
  (append (denylist-violations name forms)
          (if (emitter? name) (import-violations name forms) '())))

(define (purity-dir dir)
  (unless (directory-exists? dir) (error 'emitter-purity "missing directory ~a" dir))
  (define names (sort (filter target? (map path->string (directory-list dir))) string<?))
  (for ([r required-targets])
    (unless (member r names) (error 'emitter-purity "missing target ~a in ~a" r dir)))
  (values names
          (append* (for/list ([n names])
                     (purity-string (call-with-input-file (build-path dir n) port->string) n
                                    (build-path dir n))))))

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

(module+ main
  (define dir
    (match (current-command-line-arguments)
      [(vector) default-dir]
      [(vector p) p]
      [_ (eprintf "usage: racket checks/check-emitter-purity.rkt [compiler-dir]\n") (exit 2)]))
  (define-values (names vs0) (purity-dir dir))
  (define-values (closure vs1) (import-closure dir))
  (define vs (append vs0 vs1))
  (for ([v vs]) (eprintf "emitter-purity: ~a:~a: ~a\n" (violation-file v) (violation-line v) (violation-message v)))
  (if (null? vs)
      (printf "emitter-purity: PASS ~a modules: ~a; emitter import closure: ~a\n"
              (length names) (string-join names " ") (string-join closure " "))
      (exit 1)))

(module+ test
  (require rackunit)
  ;; The real compiler/ targets are clean, and the required ones were scanned.
  (define-values (names vs) (purity-dir default-dir))
  (check-equal? vs '())
  (for ([r required-targets]) (check-not-false (member r names)))
  (check-not-false (member "kir-interp.rkt" names))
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
  (for ([m '("kir-interp.rkt" "kir-pe.rkt" "kir-dom.rkt" "kir-verify.rkt" "kir-tv.rkt" "prims.rkt")])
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

  ;; Fail closed.
  (check-exn #rx"is empty" (lambda () (purity-string "  \n" "lower-c.rkt")))
  (check-exn #rx"missing directory" (lambda () (purity-dir "/nonexistent/compiler")))
  (define tmp (make-temporary-directory "purity~a"))
  (call-with-output-file (build-path tmp "lower.rkt") (lambda (o) (void (write-string "#lang racket/base\n" o))))
  (check-exn #rx"missing target lower-c.rkt" (lambda () (purity-dir tmp)))
  (delete-directory/files tmp))
