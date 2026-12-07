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
;;
;; Fails closed: each of lower.rkt, lower-c.rkt, abi.rkt, residual.rkt and
;; prims.rkt must exist (a fileset omission must not make the check vacuous), and
;; an unreadable or empty target is an error.
;;
;; Usage: racket checks/check-emitter-purity.rkt [compiler-dir]
(require racket/list racket/match racket/port racket/string racket/file racket/runtime-path)
(provide denied-tokens purity-string purity-dir (struct-out violation))

(struct violation (file line message) #:transparent)

(define denied-tokens
  '("NUM_ACCOUNTS" "AccountArray" "LedgerState" "deposit" "withdraw" "transfer" "freeze"
    "balances" "frozen" "ledger_ref"))
(define required-targets '("lower.rkt" "lower-c.rkt" "abi.rkt" "residual.rkt" "prims.rkt"))
(define allowed-emitter-imports '("residual.rkt" "kir-sig.rkt" "lower.rkt"))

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

(define-runtime-path default-dir "../compiler")

(module+ main
  (define dir
    (match (current-command-line-arguments)
      [(vector) default-dir]
      [(vector p) p]
      [_ (eprintf "usage: racket checks/check-emitter-purity.rkt [compiler-dir]\n") (exit 2)]))
  (define-values (names vs) (purity-dir dir))
  (for ([v vs]) (eprintf "emitter-purity: ~a:~a: ~a\n" (violation-file v) (violation-line v) (violation-message v)))
  (if (null? vs)
      (printf "emitter-purity: PASS ~a modules: ~a\n" (length names) (string-join names " "))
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
  ;; Fail closed.
  (check-exn #rx"is empty" (lambda () (purity-string "  \n" "lower-c.rkt")))
  (check-exn #rx"missing directory" (lambda () (purity-dir "/nonexistent/compiler")))
  (define tmp (make-temporary-directory "purity~a"))
  (call-with-output-file (build-path tmp "lower.rkt") (lambda (o) (void (write-string "#lang racket/base\n" o))))
  (check-exn #rx"missing target lower-c.rkt" (lambda () (purity-dir tmp)))
  (delete-directory/files tmp))
