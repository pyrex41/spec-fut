#lang rosette
;; TEST-ONLY (G1-10). Translation validation and the side artifacts on the
;; shipped specs, v1 and v2, through compile-ledger (the CLI's code path):
;;
;;  (1) compile-ledger prints nothing (the --json stdout contract: run-cli's one
;;      JSON object is the only stdout, check-mutations.rkt and cegis.rkt parse it);
;;  (2) the emitted C/Erlang are the lowerings of the validated residuals that
;;      <out>/<module>.rir records (G1-12: the residual is the only backend):
;;      kernel.c = lower-kernel-c of the .rir step and valid, <module>.erl =
;;      lower-erl of the .rir step, byte for byte;
;;  (3) <out>/<module>.rir holds the step and valid residuals, readable back;
;;      <out>/evidence/obligations.json reports TV1 and TV2 unsat, a positive
;;      range-node count, every row live, nothing pruned, and per row the erased
;;      and eliminated obligations; <out>/evidence/tv-time.json holds the timing;
;;      with an unreachable row appended, TV still holds and the row is listed
;;      under "pruned";
;;  (4) M5 (kir-pe test hook swap-select-arms) is rejected with
;;      specialize/translation-validation, and M6 (hoist-branch-binds) with
;;      specialize/residual-range, and in both cases nothing is written;
;;  (5) G2-14 (KM-13): TV2 is generic over prim-pre. On a neutral spec, a
;;      precondition table supplied to tv-range is what TV2 checks: a stricter
;;      pre on `add`, or a pre on `gt` (an op outside add/sub), is reported as
;;      specialize/residual-range; with prims.rkt's table the residual passes.
;;
;; It names ledger fields, so it lives under test-fixtures/ (kir-tv.rkt stays
;; app-neutral). Never require it outside a `test` submodule.
(module+ test
  (require rackunit json racket/runtime-path racket/match racket/list racket/string racket/file racket/port
           (only-in racket/base sha256-bytes) (only-in file/sha1 bytes->hex-string)
           "../compiler.rkt" "../residual.rkt" "residual-reader.rkt" "../diagnostics.rkt"
           (only-in "../kir-sig.rkt" parse-signature) (only-in "../lower-erl.rkt" lower-erl)
           (submod "../kir-pe.rkt" test-hooks)
           (only-in "../kir-pe.rkt" specialize pe-result-step)
           (only-in "../kir-tv.rkt" tv-range) (only-in "../prims.rkt" prim-pre)
           (only-in "../../specs/ledger-policy.rkt" rules))
  (current-bitwidth #f)

  (define-runtime-path v1-path "../../specs/ledger.json")
  (define-runtime-path v2-path "../../specs/ledger-v2.json")
  (define (load p) (call-with-input-file p read-json))
  (define (sha256-file p) (call-with-input-file p (lambda (in) (bytes->hex-string (sha256-bytes in)))))

  (define tmp (make-temporary-directory "g1-10-tv~a"))
  (define (compile-quietly spec dir)
    ;; The module name check-ledger.sh passes as --module (G2-09: no compiler default).
    (with-output-to-string (lambda () (compile-ledger spec dir (hash-ref spec 'module "ledger_ref") rules))))

  ;; v1 into tmp, v2 into tmp/v2: the layout of check-ledger.sh.
  (for ([spec-path (list v1-path v2-path)] [dir (list tmp (build-path tmp "v2"))])
    (define spec (load spec-path))
    (define label (path->string spec-path))
    (define module-name (hash-ref spec 'module "ledger_ref"))
    (define rows (hash-ref spec 'transitions))
    ;; (1)
    (check-equal? (compile-quietly spec dir) "" (format "~a: compile-ledger prints nothing" label))
    ;; (3) residuals
    (define rir (file->string (build-path dir (string-append module-name ".rir"))))
    (define in (open-input-string rir))
    (define progs
      (parameterize ([read-accept-reader #f] [read-accept-lang #f])
        (for/list ([datum (in-port read in)]) (sexp->prog datum))))
    (check-equal? (map prog-name progs) '(step valid) (format "~a: .rir holds step then valid" label))
    (check-equal? (string-append (residual->string (first progs)) (residual->string (second progs))) rir
                  (format "~a: .rir is the stable printer's output" label))
    ;; (2) the emitted C/Erlang are the lowerings of exactly these residuals
    (check-equal? (file->string (build-path dir "kernel.c"))
                  (lower-kernel-c (parse-signature spec) (first progs) (second progs))
                  (format "~a: kernel.c = lower-kernel-c(.rir step, .rir valid)" label))
    (check-equal? (file->string (build-path dir (string-append module-name ".erl")))
                  (lower-erl (first progs) module-name)
                  (format "~a: ~a.erl = lower-erl(.rir step)" label module-name))
    ;; (3) obligations
    (define ob (call-with-input-file (build-path dir "evidence" "obligations.json") read-json))
    (define tv (hash-ref ob 'translation_validation))
    (check-equal? (hash-ref tv 'step) "unsat")
    (check-equal? (hash-ref tv 'valid) "unsat")
    (check-true (> (hash-ref tv 'residual_range_nodes) 0) (format "~a: TV2 proved some add/sub nodes" label))
    (check-equal? (hash-ref ob 'pruned) '() (format "~a: nothing pruned" label))
    (define ts (hash-ref ob 'transitions))
    (check-equal? (map (lambda (t) (hash-ref t 'name)) ts) (map first rows))
    (check-equal? (map (lambda (t) (hash-ref t 'id)) ts) (range (length rows)))
    (check-true (andmap (lambda (t) (eq? (hash-ref t 'live) #t)) ts))
    (check-true (andmap (lambda (t) (pair? (hash-ref t 'erased))) ts) (format "~a: every row erases obligations" label))
    (check-true (andmap (lambda (t) (= (hash-ref t 'discharged)
                                       (+ (length (hash-ref t 'erased)) (length (hash-ref t 'eliminated)))))
                        ts)
                (format "~a: discharged = erased + eliminated, per row" label))
    ;; Contract obligations are proof-only: discharged, never erased.
    (check-not-false (for/or ([t ts]) (for/or ([e (hash-ref t 'eliminated)]) (equal? (hash-ref e 'rule) "conservation"))))
    (check-true (for*/and ([t ts] [e (hash-ref t 'eliminated)] #:when (equal? (hash-ref e 'rule) "inductive-supply"))
                  (string? (hash-ref e 'assumes #f))))
    (define tt (call-with-input-file (build-path dir "evidence" "tv-time.json") read-json))
    (check-equal? (sort (hash-keys tt) symbol<?) '(accounts module specialize_ms translation_validation_ms))
    (check-equal? (hash-ref tt 'module) module-name)
    (printf "TV-TIME ~a accounts=~a specialize_ms=~a translation_validation_ms=~a\n"
            module-name (hash-ref tt 'accounts) (hash-ref tt 'specialize_ms) (hash-ref tt 'translation_validation_ms)))

  ;; (3) pruning is reported: v1 plus an unreachable row compiles, TV still holds
  ;; (it compares against the unpruned k-step), and obligations.json lists it.
  (let* ([v1 (load v1-path)]
         [rows (hash-ref v1 'transitions)]
         [dead (list "dead" '(">" 0 ("get" "balances" 0)) "balances" "frozen" "preserve" (sixth (first rows)))]
         [dir (build-path tmp "dead")])
    (check-equal? (compile-quietly (hash-set v1 'transitions (append rows (list dead))) dir) "")
    (define ob (call-with-input-file (build-path dir "evidence" "obligations.json") read-json))
    (check-equal? (hash-ref ob 'pruned) (list (hasheq 'id 4 'name "dead")))
    (check-equal? (hash-ref (list-ref (hash-ref ob 'transitions) 4) 'live) #f)
    (check-equal? (hash-ref (list-ref (hash-ref ob 'transitions) 4) 'erased) '())
    (check-equal? (hash-ref (hash-ref ob 'translation_validation) 'step) "unsat")
    (check-true (andmap (lambda (t) (hash-ref t 'live)) (take (hash-ref ob 'transitions) 4))))

  ;; (4) M5 and M6 through compile-ledger on v1.
  (define (diagnostic-of thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                       (list (hash-ref p 'stage) (hash-ref p 'rule)))])
      (thunk) 'ok))
  (define v1 (load v1-path))
  (for ([hook (list swap-select-arms? hoist-branch-binds?)]
        [expected '(("specialize" "translation-validation") ("specialize" "residual-range"))])
    (define dir (build-path tmp "mutant"))
    (check-equal? (diagnostic-of (lambda () (parameterize ([hook #t]) (compile-quietly v1 dir)))) expected)
    (check-false (directory-exists? dir) "a rejected compile writes nothing"))

  ;; (5) G2-14 KM-13: the range obligation comes from the precondition table. The
  ;; clause adds qty (0..10) to a cell (0..100), so the add node reaches 110.
  (let ()
    (define s
      (parse-signature
       (hasheq 'signature
               (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 100 'diag "x"))
                       'selector (hasheq 'name "op")
                       'input (list (hasheq 'name "src") (hasheq 'name "qty"))
                       'output (hasheq 'tag (hasheq 'reject -1))
                       'contracts (hasheq 'keep 0))
               'transitions '())))
    (define clause
      (list 0 '("and" ("<=" 0 "src") ("and" ("<=" "src" 1) ("and" (">" "qty" 0) ("<=" "qty" 10))))
            '("set" "xs" "src" ("+" ("get" "xs" "src") "qty"))))
    (define step (pe-result-step (specialize s (list clause) '(0))))
    (define (pre-with op pre) (lambda (o) (if (eq? o op) pre (prim-pre o))))
    (check-equal? (diagnostic-of (lambda () (tv-range s step))) 'ok
                  "KM-13: prims.rkt's add pre (int64) holds")
    (check-equal? (diagnostic-of (lambda () (tv-range s step (pre-with 'add (lambda (v) (<= v 100))))))
                  '("specialize" "residual-range")
                  "KM-13: TV2 checks the supplied add precondition, not a fixed int64 range")
    (check-equal? (diagnostic-of (lambda () (tv-range s step (pre-with 'gt (lambda (v) v)))))
                  '("specialize" "residual-range")
                  "KM-13: TV2 checks every op with a precondition, not only add/sub"))

  ;; (6) G2-17: a bounded map through compile-ledger. The written obligations.json
  ;; labels each capacity obligation (array-index on a map leaf) with the map, N,
  ;; the strategy and the assumption; <module>.kir.json carries the maps record.
  (let* ([types (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
                        'Book (hasheq 'map (hasheq 'key "Qty" 'val "Qty" 'cap 3 'strategy "bounded"
                                                   'assumption "at most 3 live keys per step")))]
         [fx '(("begin" "t") ("journal-append" "t") ("journal-sync" "t") ("commit" "t"))]
         [spec (hasheq 'module "g2_17_map" 'types types
                       'signature (hasheq 'state (list (hasheq 'name "m" 'len 3 'diag "m" 'type "Book"))
                                          'selector (hasheq 'name "op")
                                          'input (list (hasheq 'name "k" 'type "Qty") (hasheq 'name "v" 'type "Qty"))
                                          'output (hasheq 'tag (hasheq 'reject -1)) 'contracts (hasheq 'keep 0))
                       'transitions (list (list "put" '("or" ("map_has" "m" "k") ("<" ("map_size" "m") 3))
                                                '("map_insert" "m" "k" "v") "keep" fx)
                                          (list "del" #t '("map_remove" "m" "k") "keep" fx)))]
         [dir (build-path tmp "map")])
    (check-equal? (with-output-to-string (lambda () (compile-ledger spec dir "g2_17_map" '()))) "")
    (define ob (call-with-input-file (build-path dir "evidence" "obligations.json") read-json))
    (define put (first (hash-ref ob 'transitions)))
    (define bounds (remove-duplicates (for/list ([e (append (hash-ref put 'erased) (hash-ref put 'eliminated))]
                                                 #:when (hash-has-key? e 'bound))
                                        (hash-ref e 'bound))))
    (check-equal? bounds (list (hasheq 'map "m" 'N 3 'strategy "bounded" 'assumption "at most 3 live keys per step"
                                       'label "bounded"))
                  "G2-17: obligations.json lists N and the assumption, labelled bounded")
    (check-equal? (hash-ref (hash-ref ob 'translation_validation) 'step) "unsat")
    (define kj (call-with-input-file (build-path dir "g2_17_map.kir.json") read-json))
    (check-equal? (map (lambda (m) (hash-ref m 'cap)) (hash-ref kj 'maps)) '(3)))

  (delete-directory/files tmp))
