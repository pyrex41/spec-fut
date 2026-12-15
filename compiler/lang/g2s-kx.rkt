#lang racket/base
;; KX-lite runner and the Shen-kernel differentials (G2S-03; G2S-DESIGN §2.4 items 3-4, §2.6;
;; G2S-R1 verdict mapping). tcb-report class: support.
;;
;; Suites (all run by default; `--suite NAME` runs one):
;;   kx        every case of lang/shen/kx/cases/ (prepended with lang/shen/kx/prelude.kx.shen) is
;;             typed by the pinned Shen under (tc +) with (maxinferences 3000000); the verdict must
;;             equal its hand label in lang/shen/kx/labels.rktd, in both directions: `pass` needs
;;             PASS, `(NAME fail F)` needs REJECT with F the rejecting definition. Labels also
;;             carry the disposition of every QM/KM/EM id of G2-DAG (twin case, value differential
;;             or no Shen schema, with the reason); the disposition list must cover exactly the id
;;             set recorded there, and every twin must name existing pass/fail cases.
;;   c7        the closed K12 excerpt lang/shen/kx/c7-k12.kx.shen must type, its inference count
;;             is recorded and must be <= 3000000 (the completed module is G2S-11's to re-measure)
;;   doc       (G2S-11) the language examples: specs/c7-shaped.g2s.shen and
;;             lang/shen/kx/doc/c5-list.g2s.shen lint clean (G2S-02); both type PASS within
;;             3M inferences (counts printed); each control of lang/shen/kx/doc/controls.rktd (NL-1,
;;             Doc-1..4, SW-2, G5-AMB, G5-COL: c7-shaped with one substitution) is REJECTed by its
;;             named definition
;;   int64     limb arithmetic (lang/shen/kernel/int64.shen) against Racket exact integers over
;;             the boundary decimals (+-2^63, +-2^61, +-2^31 ...): parse, print, add, sub, compare
;;   text      k.txt-attrs / pad / trim (lang/shen/kernel/text.shen) against Racket over UTF-8
;;   printer   the Shen canonical printer (printer.shen) against sir-canonical (g2s-table.rkt)
;;             printed here, over every form of the corpus
;;   sound     compiler/lang/kernel-sound.rkt over the kernel files
;;   kir       KX-full stage b-kir (G2S-03b): the twins of lang/shen/kx/kir/twins.rktd, each typed by
;;             the pinned Shen (no prelude) and its JSON twin parsed by kir-sig's parse-signature
;;             (G2-13, in-process). The verdict oracle is kir-sig, not a label: Shen PASS iff kir-sig
;;             accepts, Shen REJECT iff kir-sig raises a diagnostic, in both directions; ERROR or
;;             UNKNOWN on either side is red. Integrity: a fail twin is rejected by kir-sig at its
;;             site (rule and reason) and by Shen in its named definition, a pass twin is accepted
;;             by kir-sig, every fail twin has a pass neighbour; the dispositions equal the rejection
;;             sites extracted from compiler/kir-sig.rkt; recorded divergences (known) hold exactly
;;   q         KX-full stage b-q (G2S-03b): the twins of lang/shen/kx/q/twins.rktd, each DSL query typed by
;;             the pinned Shen (with the corpus prelude) and its Q-IR twin checked by q-rules'
;;             check-query-policy (G2-20, in-process, scope admin) over the Q-IR schema derived from the
;;             prelude. The verdict oracle is q-rules: Shen PASS iff q-rules accepts, in both directions;
;;             ERROR or UNKNOWN on either side is red. Integrity as suite kir: fail twins rejected at their
;;             site (rule and reason) and by Shen in g2s.q.qx, pass twins accepted, neighbours, the
;;             dispositions equal to the rejection sites extracted from q-rules.rkt and the typing
;;             functions of q-core/q-interp/q-schema; recorded divergences (known) hold exactly
;;   eff       KX-full stage b-eff (G2S-03b): the twins of lang/shen/kx/eff/twins.rktd, each module (the
;;             twins' prelude plus the case's ports and op) typed by the pinned Shen and judged by Racket:
;;             dsl-read's port forms through effect-sig's sir->ports and check-port-records, then the
;;             case's hand-translated token program through protocol-rules' check-protocol (G2-29,
;;             in-process). The verdict oracle is Racket: Shen PASS iff both accept, in both directions;
;;             ERROR or UNKNOWN on either side is red. Integrity as suite q: fail twins rejected at their
;;             site and by Shen in the named definition, pass twins accepted, neighbours, the emit tokens
;;             equal to the S-IR's emit statements, the dispositions equal to the rejection sites
;;             extracted from effect-sig.rkt and protocol-rules.rkt; recorded divergences hold exactly
;;   op        KX-full stage b-op (G2S-03b): the twins of lang/shen/kx/op/twins.rktd, each module (the
;;             twins' prelude plus the case's ports and op) typed by the pinned Shen and judged by op-elab
;;             (G2-34, in-process): dsl-read's S-IR through op-check-forms, which elaborates every op to
;;             its machine and judges it over every flag valuation and dry value (port records through
;;             effect-sig, every path's token program through check-protocol). The verdict oracle is
;;             op-elab: Shen PASS iff op-elab accepts, in both directions; ERROR or UNKNOWN on either side
;;             is red. Integrity as suite eff: fail twins rejected at their site (and, for the wrapper
;;             sites, with the inner rule's text) and by Shen in the named definition, pass twins
;;             accepted, minimal-edit neighbours, the dispositions equal to the rejection sites extracted
;;             from op-elab.rkt; recorded divergences hold exactly
;;   gread     (G2S-04a) G-READ: every synthetic module (gread-modules below) is read by dsl-read.rkt
;;             and by the Shen reader lang/shen/kernel/sir.shen (with printer.shen and the inactive
;;             forms.shen), each twice; the printed S-IR must be byte-identical between the readers
;;             and between the runs. A mismatch is red; a Shen crash, timeout or exhausted budget is
;;             UNKNOWN (also red here: UNKNOWN is never PASS). Prints each module's source sha256
;;             (G2S-R4) and form count, and the reader-pair size against the G2S-DESIGN §8.1 R3
;;             trigger (2.5k lines)
;;   bridge    (G2S-04a) shen-bridge.rkt's verdict mapping on live runs of the pinned shen-jit: SB-1 a
;;             trapped type error (exit 0, sentinel printed) is reject, never pass; SB-2 an exhausted
;;             maxinferences is unknown; SB-3 an exit-0 run without this run's sentinel is error
;;   core      (G2S-04b) dsl-read's typed core: the ledger fixture lang/shen/kx/gread/ledger-core.g2s.shen
;;             gives kir-sig's sig of specs/ledger.json (type slots erased) and its transition rows
;;             exactly; every defn of the G-READ corpus is covered or rejected as core-expected says,
;;             covered words using only + - = != <= > and if; controls RD-4, RD-5, DV-1 rejected with
;;             their reason, their pass neighbours accepted (Racket only, no Shen)
;;   l0        (G2S-05) L0: specs/ledger.g2s.shen's machines ledger and ledger-v2 on the seed-42
;;             corpora, three legs per machine (see suite-l0): the JSON oracle's corpus equals the
;;             golden pins, k-step over dsl-read's typed core equals oracle-expected, and sir-eval
;;             (lang/shen/sir-eval/machine.shen) over the Shen reader's S-IR equals it, twice
;;   l1        (G2S-05b) L1 on the typed fixture typed-rp (shape_typed restricted to reset and peek):
;;             the DSL spelling specs/typed-rp.g2s.shen and the JSON one (checks/mutant-build.rkt
;;             shape-spec typed-rp) identical (types, sig, rows, checked clauses), then sir-eval on typed
;;             frames against k-step D-conc on the erased frames, decoded with the elaborator's dec,
;;             twice (see suite-l1)
;;   l4        (G2S-10) L4 end to end: sir-eval over specs/ledger.g2s.shen against the lowered C worker
;;             and Erlang module of ledger and ledger-v2 on the golden-pinned input corpora, byte-equal
;;             (see suite-l4); the C7 step machine leg waits for G2S-07
;;   ledger    (G2S-04c) the ledger in the DSL: per machine of specs/ledger.g2s.shen (ledger, ledger-v2)
;;             dsl-read's typed core against specs/ledger.k2.json / ledger-v2.k2.json (G2-18): sig equal
;;             (kir-sig, type slots erased as in suite core), transition rows and kir-verify's checked
;;             clauses equal; the compiled kernel.c, kir_abi.h, .erl and .rir byte-identical; the K-IR
;;             oracle over the core gives the golden-pinned corpora (Racket only, no Shen)
;;   l2        (G2S-06′a) L2: sir-eval's queries and DML (lang/shen/sir-eval/q.shen) against q-interp
;;             (Q-conc) on the q-oracle DB and the NULL, contains, strict, lock and transaction
;;             corpora plus lang/shen/kx/l2/, through compiler/lang/l2-diff.rkt (see suite-l2); the
;;             cases without a DSL spelling must equal lang/shen/kx/l2/skips.rktd
;;   dx        (G2S-06′a) DX: every defn of specs/c7-shaped.g2s.shen and of the KX prelude, native
;;             define vs sir-eval of its S-IR on boundary arguments (see suite-dx)
;;   l3        (G2S-07) L3: sir-eval's ops (lang/shen/sir-eval/op.shen) against the test-only stepping
;;             loop compiler/lang/l3-loop.rkt over specs/c7-shaped.g2s.shen as-is and under dev-4224
;;             (see suite-l3), with the fg-f4 trace subset and the pinned skips lang/shen/kx/l3/skips.rktd
;;             G2S-08′: each case also carries its X3 lines (inv.shen vs inv-x1's claim-holds), and the
;;             variant dev-4228-fix runs too (n6's op)
;;   inv       (G2S-08′) the invariants of specs/c7-shaped.g2s.shen: X2 (the elaborated Q-IR = the
;;             L2-validated twins), X1 (inv-x1.rkt: the verdict table = lang/shen/kx/inv/expected.rktd,
;;             every source sha256 = specs/c7-shaped.g2s.shen's, n3's cited set = its relies), the
;;             controls INV-M3, INV-M4, INV-M5′ and NONDSL-1, and the replay of every witness model
;;             through the L3 loop and sir-eval (see suite-inv)
;;   x1op      (G2S-08′) X1-OP: inv-x1's op semantics (sym-run / run-op, which every X1 verdict rests
;;             on) against the L3 loop on every L3 case, as-is / dev-4224 / dev-4228-fix, and as-is /
;;             dev-4228-fix with the tenant's name index (see suite-x1op)
;;   mutants   each checks/mutants/<M>.patch applied to a scratch copy must turn its suite red (and,
;;             where the entry lists them, print the named lines: the leg it must be caught on)
;;
;; Verdict mapping (G2S-R1): every Shen leg runs through compiler/lang/shen-bridge.rkt (G2S-04a),
;; which owns the mapping, the sentinel and the bounds (see its header; its unit tests carry the
;; SB-1..3 shapes and the timeout). A KX `pass` label needs PASS, a `fail` label needs REJECT by the
;; definition recorded with the label; UNKNOWN and ERROR match no KX label, so they are KX red.
;; The shen binary: $SHEN_BIN, else shen-jit on PATH (the flake's g2s check puts the pinned one
;; there). The stale local 43.4 build is never evidence (G2S-R3): (version) must be 43.7.
;;
;;   racket compiler/lang/g2s-kx.rkt [--suite S] [--root DIR] [--keep DIR]
;;   racket compiler/lang/g2s-kx.rkt --module FILE [--import FILE]...   (the typecheck command, G2S-11:
;;             types one module and prints `g2s-typecheck: FILE verdict=V [rejector=F] inferences=N`;
;;             exit 0 iff PASS. Imports are prepended in order; their sha256 pins are not checked here)
(require racket/list racket/string racket/file racket/port racket/system racket/runtime-path racket/match file/sha1 (only-in racket/future processor-count)
         "g2s-table.rkt" "g2s-gen.rkt" "g2s-decl.rkt" "kernel-sound.rkt" "g2s-lint.rkt"
         "shen-bridge.rkt" "dsl-read.rkt"
         (only-in "../kir-sig.rkt" parse-signature sig sig-fields sig-selector sig-inputs sig-outputs sig-field sig-port)
         (only-in json read-json write-json)
         (only-in "../diagnostics.rkt" exn:diagnostic? exn:diagnostic-payload))
(provide int64-cases text-cases kir-verdict kir-spec kir-sig-sites)

(define-runtime-path here-dir ".")
(define root (make-parameter (simplify-path (build-path here-dir 'up 'up))))
(define (R . ps) (apply build-path (root) ps))
(define kernel-files '("int64.shen" "text.shen" "values.shen" "terms.shen" "printer.shen" "forms.shen"))
(define (kernel-path f) (R "lang" "shen" "kernel" f))

;; a Shen leg through the bridge: (values verdict rejector output)
(define (run-shen args #:timeout [secs 600]) (shen-run args #:timeout secs))

(define (inferences out)
  (define ms (regexp-match* #rx"typechecked in ([0-9]+) inferences" out #:match-select cadr))
  (if (null? ms) 0 (string->number (last ms))))

;; ---------------------------------------------------------------- typing one module
(define (gen-dir!)
  (define d (make-temporary-directory "g2s-kx-~a"))
  (write-outputs (read-table) d)
  d)

(define (type-module module-path gen)
  (define-values (pp dp) (write-decls (read-table) module-path gen))
  (define args
    (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) kernel-files)
            (list "-l" (path->string pp) "-e" "(tc +)" "-e" "(maxinferences 3000000)"
                  "-l" (path->string (build-path gen "g2s-kernel-schemata.shen")) "-l" (path->string dp)
                  "-e" "(tc -)" "-e" "(set g2s.active true)" "-e" "(tc +)"
                  "-l" (path->string module-path))))
  (define-values (v who out) (run-shen args))
  (values v who (inferences out) out))

;; --module with --import: the imported modules' bytes are prepended, in order, to a copy of the
;; module (as suite kx prepends the prelude), so g2s-decl sees every imported declaration. The
;; caller pins each import by its sha256 (K1); this command does not check the pins.
(define (import-closed-module module-file imports gen)
  (define src (path->complete-path module-file))
  (if (null? imports) src
      (let ([p (build-path gen (let-values ([(b n d) (split-path src)]) n))])
        (call-with-output-file p #:exists 'truncate
          (lambda (o) (for ([f (append imports (list module-file))]) (write-bytes (file->bytes f) o) (newline o))))
        p)))

(define (read-labels) (call-with-input-file (R "lang" "shen" "kx" "labels.rktd") read))

(define (case-module name gen [sub "cases"])
  (define p (build-path gen (string-append name ".kx.shen")))
  (call-with-output-file p #:exists 'truncate
    (lambda (o)
      (write-bytes (file->bytes (R "lang" "shen" "kx" "prelude.kx.shen")) o)
      (write-bytes (file->bytes (R "lang" "shen" "kx" sub (string-append name ".kx.shen"))) o)))
  p)

(define (suite-kx gen)
  (define L (read-labels))
  (define cases (cdr (assq 'cases L)))
  (define files (sort (for/list ([f (directory-list (R "lang" "shen" "kx" "cases"))]
                                 #:when (regexp-match? #rx"[.]kx[.]shen$" (path->string f)))
                        (regexp-replace #rx"[.]kx[.]shen$" (path->string f) ""))
                      string<?))
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (unless (equal? (sort (map (lambda (c) (symbol->string (car c))) cases) string<?) files)
    (bad! "labels and case files differ: ~a" (remove* (map (lambda (c) (symbol->string (car c))) cases) files)))
  (define max-inf 0)
  (for ([c cases])
    (define name (symbol->string (car c)))
    (define want (cadr c))
    (define want-who (and (eq? want 'fail) (pair? (cddr c)) (caddr c)))
    (define-values (v who n out) (if (member name files) (type-module (case-module name gen) gen) (values 'missing #f 0 "")))
    (set! max-inf (max max-inf n))
    (printf "KX ~a label=~a~a shen=~a~a inferences=~a\n" name want (if want-who (format "/~a" want-who) "")
            v (if who (format "/~a" who) "") n)
    (match c
      [(list _ 'pass) (unless (eq? v 'pass) (bad! "~a: label pass, Shen ~a~a" name v (detail v out)))]
      [(list _ 'fail (? symbol? f))
       (cond [(eq? v 'pass) (bad! "~a: label fail, Shen pass" name)]
             [(not (eq? v 'reject)) (bad! "~a: label fail, Shen ~a (not a typing rejection)~a" name v (detail v out))]
             [(not (eq? who f)) (bad! "~a: label fail by ~a, Shen rejected in ~a" name f who)])]
      [_ (bad! "~a: KX label must be pass or (fail REJECTING-DEFINITION), not ~s" name (cdr c))]))
  ;; neighbours: every fail case is paired with exactly one pass case
  (define nbs (cdr (or (assq 'neighbours L) '(neighbours))))
  (define fails (for/list ([c cases] #:when (eq? (cadr c) 'fail)) (car c)))
  (unless (equal? (sort (map car nbs) symbol<?) (sort fails symbol<?))
    (bad! "neighbours must list every fail case exactly once: ~a" (append (remove* (map car nbs) fails) (remove* fails (map car nbs)))))
  (for ([nb nbs])
    (match nb
      [(list f (? symbol? p)) (unless (equal? (assq p cases) (list p 'pass)) (bad! "neighbour of ~a: ~a is not a pass case" f p))]
      [_ (bad! "malformed neighbour ~s" nb)]))
  ;; known-behaviour assertions (outside KX): the verdict must be exactly the recorded one
  (for ([c (cdr (assq 'known L))])
    (define name (symbol->string (car c)))
    (define-values (v who n out) (type-module (case-module name gen "known") gen))
    (printf "KNOWN ~a expect=~a shen=~a\n" name (cadr c) v)
    (unless (eq? v (cadr c)) (bad! "known ~a: expected ~a, Shen ~a" name (cadr c) v)))
  ;; dispositions: exactly the recorded G2-DAG id set; twins name existing cases
  (define ids (cdr (assq 'g2-dag-ids L)))
  (define disp (cdr (assq 'dispositions L)))
  (unless (equal? (sort (map car disp) symbol<?) (sort ids symbol<?))
    (bad! "dispositions ~a do not equal the G2-DAG id set" (remove* ids (map car disp))))
  (for ([d disp])
    (match d
      [(list id 'twin cs ...) (for ([c cs]) (unless (assq c cases) (bad! "~a: twin ~a has no case" id c)))
                              (unless (and (ormap (lambda (c) (eq? (cadr (assq c cases)) 'fail)) (filter (lambda (c) (assq c cases)) cs))) (bad! "~a: no fail twin" id))]
      [(list id 'differential suite (? string?)) (void)]
      [(list id 'no-schema (? string?)) (void)]
      [_ (bad! "malformed disposition ~s" d)]))
  (printf "KX cases=~a dispositions=~a twins=~a max-inferences=~a\n" (length cases) (length disp)
          (length (filter (lambda (d) (eq? (cadr d) 'twin)) disp)) max-inf)
  (reverse problems))

;; doc (G2S-11): the language examples and their must-fail controls (lang/shen/kx/doc/controls.rktd).
;; Every LINT module lints clean (G2S-02); MODULE and every TYPECHECK module type PASS within 3M inferences;
;; each control's fixture (MODULE with its needle replaced exactly once) is REJECTed by its named definition.
(define (suite-doc gen)
  (define C (call-with-input-file (R "lang" "shen" "kx" "doc" "controls.rktd") read))
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (for ([f (cdr (assq 'lint C))])
    (define ds (lint-file (R f)))
    (printf "DOC lint ~a findings=~a\n" f (length ds))
    (for ([d ds]) (bad! "~a:~a: ~a: ~a" f (diag-line d) (diag-code d) (diag-msg d))))
  (define mod (cadr (assq 'module C)))
  (define src (file->string (R mod)))
  (define-values (v who n out) (type-module (R mod) gen))
  (printf "DOC ~a verdict=~a inferences=~a (maxinferences 3000000)\n" mod v n)
  (unless (eq? v 'pass) (bad! "~a: Shen ~a~a" mod v (detail v out)))
  (unless (<= n 3000000) (bad! "~a: ~a inferences > 3M" mod n))
  ;; K11 (DSL-KERNEL, normative via G2S-LANGUAGE §1): each deviation's replace target occurs exactly
  ;; once in its op as written (before template expansion), compared as a form
  (for ([f (cdr (assq 'lint C))])
    (for ([m (deviation-target-counts (call-with-input-file (R f) read-shen-forms))])
      (printf "DOC deviation ~a ~a replace#~a occurrences=~a\n" f (car m) (cadr m) (caddr m))
      (unless (= (caddr m) 1)
        (bad! "~a: deviation ~a replace #~a: its target occurs ~a times in the op (K11: exactly once)" f (car m) (cadr m) (caddr m)))))
  (for ([f (cdr (or (assq 'typecheck C) '(typecheck)))])
    (define-values (v1 who1 n1 out1) (type-module (R f) gen))
    (printf "DOC ~a verdict=~a~a inferences=~a (maxinferences 3000000)\n" f v1 (if who1 (format "/~a" who1) "") n1)
    (unless (eq? v1 'pass) (bad! "~a: Shen ~a~a" f v1 (detail v1 out1)))
    (unless (<= n1 3000000) (bad! "~a: ~a inferences > 3M" f n1)))
  (for ([c (cdr (assq 'controls C))])
    (match c
      [(list id (? string? needle) (? string? repl) (? symbol? want))
       (define k (length (regexp-match-positions* (regexp-quote needle) src)))
       (cond
         [(not (= k 1)) (bad! "~a: needle occurs ~a times in ~a (must be exactly once)" id k mod)]
         [else
          (define p (build-path gen (format "~a-~a.g2s.shen" (string-downcase (symbol->string id)) "fixture")))
          (call-with-output-file p #:exists 'truncate
            (lambda (o) (write-string (string-replace src needle repl #:all? #f) o)))
          (define-values (v2 who2 n2 out2) (type-module p gen))
          (printf "DOC control ~a want=reject/~a shen=~a~a\n" id want v2 (if who2 (format "/~a" who2) ""))
          ;; the Shen error tail, so the log shows what each control was rejected for
          (for ([l (string-split (tail-lines out2 3) "\n")]) (printf "DOC control ~a | ~a\n" id l))
          (unless (and (eq? v2 'reject) (eq? who2 want))
            (bad! "~a: want REJECT by ~a, Shen ~a~a~a" id want v2 (if who2 (format " by ~a" who2) "") (detail v2 out2)))])]
      [_ (bad! "malformed control ~s" c)]))
  (reverse problems))

(define (detail v out) (if (eq? v 'pass) "" (string-append "\n" (tail-lines out 6))))
;; K11 counts: for each (deviation D (of OP) ... (replace TARGET NEW) ...) the number of subforms of
;; (op OP ...) equal to TARGET, as (D index count); an op that is absent counts 0
(define (deviation-target-counts forms)
  (define (count x t)
    (+ (if (equal? x t) 1 0)
       (cond [(pair? t) (for/sum ([e t]) (count x e))]
             [(bracket? t) (for/sum ([e (bracket-items t)]) (count x e))]
             [else 0])))
  (define (op-named o) (for/first ([f forms] #:when (and (pair? f) (eq? (car f) 'op) (pair? (cdr f)) (eq? (cadr f) o))) f))
  (append*
   (for/list ([d forms] #:when (and (pair? d) (eq? (car d) 'deviation) (pair? (cdr d))))
     (define of (for/first ([c (cddr d)] #:when (and (pair? c) (eq? (car c) 'of) (pair? (cdr c)))) (cadr c)))
     (define op (and of (op-named of)))
     (for/list ([c (filter (lambda (c) (and (pair? c) (eq? (car c) 'replace) (pair? (cdr c)))) (cddr d))] [i (in-naturals 1)])
       (list (cadr d) i (if op (count (cadr c) op) 0))))))
(define (suite-c7 gen)
  (define-values (v who n out) (type-module (R "lang" "shen" "kx" "c7-k12.kx.shen") gen))
  (printf "C7 K12-closed verdict=~a inferences=~a (maxinferences 3000000)\n" v n)
  (append (if (eq? v 'pass) '() (list (format "c7: Shen ~a\n~a" v (tail-lines out 15))))
          (if (<= n 3000000) '() (list (format "c7: ~a inferences > 3M" n)))
          (append-map (lambda (f) (fixture-pass f gen)) g2s-03c-fixtures)))
;; G2S-03c fixtures (orchestrator ruling 2026-12-10), typed standalone like the K12 excerpt: the C5
;; example with text255 declared (the page schemas) and a probe op writing with update-present
;; (DML in g2s.op). Each must PASS within 3M inferences.
(define g2s-03c-fixtures '("c5-list.kx.shen" "c5-probe.kx.shen"))
(define (fixture-pass f gen)
  (define-values (v who n out) (type-module (R "lang" "shen" "kx" f) gen))
  (printf "C7 fixture ~a verdict=~a~a inferences=~a (maxinferences 3000000)\n" f v (if who (format "/~a" who) "") n)
  (append (if (eq? v 'pass) '() (list (format "~a: Shen ~a\n~a" f v (tail-lines out 15))))
          (if (<= n 3000000) '() (list (format "~a: ~a inferences > 3M" f n)))))
(define (tail-lines s k) (let ([ls (string-split s "\n")]) (string-join (take-right ls (min k (length ls))) "\n")))

;; ---------------------------------------------------------------- KX-full stage b-kir (G2S-03b)
;; kir-sig's verdict on a jsexpr spec: (values 'pass #f #f) | (values 'reject RULE REASON) for a
;; kir-sig diagnostic | (values 'error #f MESSAGE) for any other failure (never a rejection)
(define (kir-verdict spec)
  (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                     (values 'reject (hash-ref p 'rule #f) (hash-ref p 'reason "")))]
                  [exn:fail? (lambda (e) (values 'error #f (exn-message e)))])
    (parse-signature spec)
    (values 'pass #f #f)))

;; the minimal signature around a twin's use: one plain state field, an untyped selector (or the
;; typed one of (sel T rows)), no inputs, the output tag, and (out T [V]) an output field r of
;; type T with reject_values r = V
(define (kir-spec types use)
  (define (row n) (list n #t 0 'null '()))
  (define-values (selector rows fields rv)
    (match use
      [(list 'out (? string? t)) (values (hasheq 'name "op") '() (list (hasheq 'name "r" 'type t)) #f)]
      [(list 'out (? string? t) (? exact-integer? v)) (values (hasheq 'name "op") '() (list (hasheq 'name "r" 'type t)) (hasheq 'r v))]
      [(list 'sel (? string? t) (list (? string? ns) ...)) (values (hasheq 'name "op" 'type t) (map row ns) '() #f)]
      [_ (error 'kir-spec "bad twin use ~s" use)]))
  (hasheq 'types types
          'signature (hasheq 'state (list (hasheq 'name "bal" 'len 1 'diag "bal" 'min 0 'max 10))
                             'selector selector 'input '()
                             'output (let ([o (hasheq 'tag (hasheq 'reject -1))])
                                       (let* ([o (if (null? fields) o (hash-set o 'fields fields))])
                                         (if rv (hash-set o 'reject_values rv) o)))
                             'contracts (hasheq))
          'transitions rows))

;; every rejection site of kir-sig.rkt: (RULE FORMAT) for (fail RULE FORMAT ...), (RULE "unique! W")
;; for (unique! RULE W ...) with W a literal or (format W ...)
(define (kir-sig-sites file)
  (define m (parameterize ([read-accept-reader #t] [read-accept-lang #t]) (call-with-input-file file read)))
  (define acc '())
  (let walk ([x m])
    (when (pair? x)
      (match x
        [(list 'fail (? string? r) (? string? f) _ ...) (set! acc (cons (list r f) acc))]
        [(list 'unique! (? string? r) (? string? w) _ ...) (set! acc (cons (list r (string-append "unique! " w)) acc))]
        [(list 'unique! (? string? r) (list 'format (? string? w) _ ...) _ ...) (set! acc (cons (list r (string-append "unique! " w)) acc))]
        [_ (void)])
      (when (list? x) (for-each walk x))))
  (reverse acc))
;; a site's FORMAT as a regexp over the diagnostic reason (~a/~s match anything)
(define (site-rx fmt)
  (define f (if (string-prefix? fmt "unique! ") (string-append "duplicate " (substring fmt 8) " ~s") fmt))
  (pregexp (string-append "^" (string-join (map regexp-quote (regexp-split #rx"~[as]" f)) ".*") "$")))

(define (read-twins) (call-with-input-file (R "lang" "shen" "kx" "kir" "twins.rktd") read))

;; Shen-free half of suite kir (also run by the test submodule, so `kir` checks it): dispositions vs
;; the extracted sites, roles, neighbours, and every twin's kir-sig verdict against its role/site
(define (kir-twin-structure L)
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (define disp (cdr (assq 'dispositions L)))
  (define cases (cdr (assq 'cases L)))
  (define sites (kir-sig-sites (R "compiler" "kir-sig.rkt")))
  (define keyed (for/list ([d disp]) (list (list-ref d 1) (list-ref d 2))))
  (unless (and (= (length keyed) (length (remove-duplicates keyed))) (equal? (sort (map (lambda (x) (format "~s" x)) keyed) string<?) (sort (map (lambda (x) (format "~s" x)) sites) string<?)))
    (bad! "kir dispositions do not equal kir-sig.rkt's rejection sites: missing ~s, extra ~s" (remove* keyed sites) (remove* sites keyed)))
  (define (disp-of id) (assq id disp))
  (define (case-site c) (match c [(list _ 'pass site _ ...) site] [(list _ 'fail site _ ...) site] [_ #f]))
  (for ([d disp])
    (match d
      [(list id (? string?) (? string?) 'twin)
       (unless (for/or ([c cases]) (and (eq? (cadr c) 'fail) (eq? (case-site c) id))) (bad! "kir site ~a is a twin but has no fail twin" id))]
      [(list id (? string?) (? string?) 'no-schema (? string?)) (void)]
      [_ (bad! "malformed kir disposition ~s" d)]))
  (for ([c cases])
    (match c
      [(list name 'pass site (? string?) (? hash? types) use)
       (unless (disp-of site) (bad! "~a: unknown site ~a" name site))
       (define-values (v rule why) (kir-verdict (kir-spec types use)))
       (unless (eq? v 'pass) (bad! "~a: pass twin, kir-sig ~a ~a ~a" name v rule why))]
      [(list name 'fail site (? symbol? who) (? string?) (? hash? types) use)
       (define d (disp-of site))
       (cond
         [(not (and d (eq? (list-ref d 3) 'twin))) (bad! "~a: fail twin cites ~a, not a twin site" name site)]
         [else
          (define-values (v rule why) (kir-verdict (kir-spec types use)))
          (unless (and (eq? v 'reject) (equal? rule (list-ref d 1)) (regexp-match? (site-rx (list-ref d 2)) why))
            (bad! "~a: fail twin at ~a, kir-sig ~a ~a ~s (want rule ~a, reason ~s)" name site v rule why (list-ref d 1) (list-ref d 2)))])]
      [_ (bad! "malformed kir case ~s" c)]))
  (define fails (for/list ([c cases] #:when (eq? (cadr c) 'fail)) (car c)))
  (define nbs (cdr (assq 'neighbours L)))
  (unless (equal? (sort (map car nbs) symbol<?) (sort fails symbol<?))
    (bad! "kir neighbours must list every fail twin exactly once: ~a" (append (remove* (map car nbs) fails) (remove* fails (map car nbs)))))
  (for ([nb nbs])
    (match nb
      [(list f (? symbol? p)) (unless (let ([c (assq p cases)]) (and c (eq? (cadr c) 'pass))) (bad! "kir neighbour of ~a: ~a is not a pass twin" f p))]
      [_ (bad! "malformed kir neighbour ~s" nb)]))
  (for ([k (cdr (assq 'known L))])
    (match k
      [(list name (? symbol?) site (? string?) (? hash? types) use (? string?))
       (define d (disp-of site))
       (define-values (v rule why) (kir-verdict (kir-spec types use)))
       (unless (and d (eq? v 'reject) (equal? rule (list-ref d 1)) (regexp-match? (site-rx (list-ref d 2)) why))
         (bad! "known ~a: kir-sig ~a ~a ~s, not a rejection at ~a" name v rule why site))]
      [_ (bad! "malformed kir known ~s" k)]))
  (reverse problems))

(define (suite-kir gen)
  (define L (read-twins))
  (define problems (kir-twin-structure L))
  (define (bad! fmt . xs) (set! problems (append problems (list (apply format fmt xs)))))
  (define (shen-of name text)
    (define p (build-path gen (format "kir-~a.kx.shen" name)))
    (call-with-output-file p #:exists 'truncate (lambda (o) (write-string text o) (newline o)))
    (type-module p gen))
  (define agree 0)
  (for ([c (cdr (assq 'cases L))])
    (match-define (list name role site rest ...) c)
    (define-values (who text types use)
      (if (eq? role 'fail) (apply values rest) (apply values #f rest)))
    (define-values (sv swho n out) (shen-of name text))
    (define-values (kv rule why) (kir-verdict (kir-spec types use)))
    (printf "KXK ~a role=~a shen=~a~a kir=~a~a\n" name role sv (if swho (format "/~a" swho) "") kv (if rule (format "/~a" rule) ""))
    (cond
      [(not (memq sv '(pass reject))) (bad! "~a: Shen ~a (not a verdict)~a" name sv (detail sv out))]
      [(not (memq kv '(pass reject))) (bad! "~a: kir-sig ~a ~a" name kv why)]
      [(not (eq? sv kv)) (bad! "~a: Shen ~a, kir-sig ~a~a" name sv kv (if why (format " (~a: ~a)" rule why) ""))]
      [(and who (not (eq? swho who))) (bad! "~a: Shen rejected in ~a, twin names ~a" name swho who)]
      [else (set! agree (add1 agree))]))
  (for ([k (cdr (assq 'known L))])
    (match-define (list name want site text types use why) k)
    (define-values (sv swho n out) (shen-of name text))
    (printf "KXK known-divergence ~a shen=~a (recorded ~a) kir=reject at ~a\n" name sv want site)
    (unless (eq? sv want) (bad! "known ~a: Shen ~a, recorded ~a (re-rule the divergence)" name sv want)))
  (printf "KXK twins=~a agree=~a known=~a sites=~a twin-sites=~a\n" (length (cdr (assq 'cases L))) agree
          (length (cdr (assq 'known L))) (length (cdr (assq 'dispositions L)))
          (length (filter (lambda (d) (eq? (list-ref d 3) 'twin)) (cdr (assq 'dispositions L)))))
  problems)

;; ---------------------------------------------------------------- KX-full stage b-q (G2S-03b)
;; q-rules (G2-20) is #lang rosette: it is loaded on demand, so --module (the typecheck command) and
;; the other suites never load rosette.
(define (q-rules-fn name) (dynamic-require (R "compiler" "q-rules.rkt") name))
(define (q-schema-fn name) (dynamic-require (R "compiler" "q-schema.rkt") name))
;; q-rules' verdict on a Q-IR query at the fixed scope "admin": (values 'pass #f #f) | (values 'reject
;; RULE REASON) for a q-rules diagnostic | (values 'error #f MESSAGE) for any other failure
(define (q-verdict schema-j qir params)
  (define parse (q-schema-fn 'parse-q-schema))
  (define policy (q-rules-fn 'check-query-policy))
  (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                     ;; schema-check carries the q-core error through Rosette's VC boundary,
                                     ;; which prefixes "[assert] " to the message
                                     (values 'reject (hash-ref p 'rule #f) (regexp-replace #rx"^\\[assert\\] " (hash-ref p 'reason "") "")))]
                  [exn:fail? (lambda (e) (values 'error #f (exn-message e)))])
    (policy "admin" qir (parse schema-j) params)
    (values 'pass #f #f)))

;; the Q-IR schema of the prelude's table forms: int / newtype-of-int -> int, text -> text, bool -> bool
(define (q-schema-of prelude)
  (define forms (with-input-from-string prelude (lambda () (for/list ([x (in-port read)]) x))))
  (define types (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'type))) (cons (cadr f) (caddr f))))
  (define (class t)
    (match t
      [(? symbol?) (let ([d (assq t types)]) (if d (class (cdr d)) (error 'q-schema-of "unknown type ~s" t)))]
      [(list 'newtype b) (class b)]
      [(list* 'int _) "int"] [(list* 'text _) "text"] [(list* 'bool _) "bool"]
      [_ (error 'q-schema-of "no Q-IR class for ~s" t)]))
  (hasheq 'tables
          (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'table)))
            (define cl (lambda (k) (let ([c (assq k (cddr f))]) (and c (cdr c)))))
            (hasheq 'name (symbol->string (cadr f))
                    'database (symbol->string (car (cl 'db)))
                    'columns (for/list ([c (cl 'columns)])
                               (match c
                                 [(list n t (and nn (or 'not-null 'null)))
                                  (hasheq 'name (symbol->string n) 'type (class t) 'not_null (eq? nn 'not-null))]))))))

;; every rejection site on check-query-policy's typing path (see lang/shen/kx/q/twins.rktd)
(define q-site-defs
  '(("q-core.rkt" normalize-params params-lookup infer-expr-type infer-q-schema verify-noninterference)
    ("q-interp.rkt" assert-concrete-ast! col-index-and-spec parse-qualified-ref resolve-join-col resolve-single-col parse-project-item)
    ("q-schema.rkt" parse-q-type schema-table)))
(define (q-rules-sites)
  (define (read-mod f) (parameterize ([read-accept-reader #t] [read-accept-lang #t]) (call-with-input-file (R "compiler" f) read)))
  (define (fmt-of x) (match x [(? string? f) f] [(list 'format (? string? f) _ ...) f] [_ #f]))
  (define acc '())
  (define (collect x rule)
    (let walk ([x x] [rule rule])
      (when (pair? x)
        (match x
          [(list 'module+ 'test _ ...) (void)]
          [(list 'error (list 'quote (and who (or 'q-core 'q-schema))) (? string? f) _ ...)
           (set! acc (cons (list "schema-check" (format "~a: ~a" who f)) acc))]
          [(list 'reject (? string? r) _ (app fmt-of (? string? f))) (set! acc (cons (list r f) acc))]
          [(list 'raise-diagnostic (app fmt-of (? string? f)) _ ...) (set! acc (cons (list (if (string? rule) rule "rule") f) acc))]
          [(list 'parameterize (list bs ...) body ...)
           (define r (for/or ([b bs]) (match b [(list 'current-rule v) v] [_ #f])))
           (for ([b body]) (walk b (or r rule)))]
          [_ (when (list? x) (for ([y x]) (walk y rule)))]))))
  (collect (read-mod "q-rules.rkt") #f)
  (for ([spec q-site-defs])
    (let walk ([x (read-mod (car spec))])
      (when (pair? x)
        (match x
          [(list 'define (list* (? symbol? n) _) body ...) #:when (memq n (cdr spec)) (collect body #f)]
          [_ (when (list? x) (for-each walk x))]))))
  (remove-duplicates (reverse acc)))

(define (read-q-twins) (call-with-input-file (R "lang" "shen" "kx" "q" "twins.rktd") read))

;; Shen-free half of suite q (also run by the test submodule, so `kir` checks it)
(define (q-twin-structure L)
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (define schema (q-schema-of (cadr (assq 'prelude L))))
  (define disp (cdr (assq 'dispositions L)))
  (define cases (cdr (assq 'cases L)))
  (define sites (q-rules-sites))
  (define keyed (for/list ([d disp]) (list (list-ref d 1) (list-ref d 2))))
  (unless (and (= (length keyed) (length (remove-duplicates keyed)))
               (equal? (sort (map (lambda (x) (format "~s" x)) keyed) string<?) (sort (map (lambda (x) (format "~s" x)) sites) string<?)))
    (bad! "q dispositions do not equal the q-rules typing path's rejection sites: missing ~s, extra ~s" (remove* keyed sites) (remove* sites keyed)))
  (define (disp-of id) (assq id disp))
  (define (rejects-at? d v rule why) (and d (eq? v 'reject) (equal? rule (list-ref d 1)) (regexp-match? (site-rx (list-ref d 2)) why)))
  (for ([d disp])
    (match d
      [(list id (? string?) (? string?) 'twin)
       (unless (for/or ([c cases]) (and (eq? (cadr c) 'fail) (eq? (caddr c) id))) (bad! "q site ~a is a twin but has no fail twin" id))]
      [(list id (? string?) (? string?) 'no-schema (? string?)) (void)]
      [_ (bad! "malformed q disposition ~s" d)]))
  (for ([c cases])
    (match c
      [(list name 'pass site (? string?) qir (? list? ps))
       (unless (disp-of site) (bad! "~a: unknown site ~a" name site))
       (define-values (v rule why) (q-verdict schema qir ps))
       (unless (eq? v 'pass) (bad! "~a: pass twin, q-rules ~a ~a ~a" name v rule why))]
      [(list name 'fail site (? symbol?) (? string?) qir (? list? ps))
       (define d (disp-of site))
       (cond
         [(not (and d (eq? (list-ref d 3) 'twin))) (bad! "~a: fail twin cites ~a, not a twin site" name site)]
         [else
          (define-values (v rule why) (q-verdict schema qir ps))
          (unless (rejects-at? d v rule why)
            (bad! "~a: fail twin at ~a, q-rules ~a ~a ~s (want rule ~a, reason ~s)" name site v rule why (list-ref d 1) (list-ref d 2)))])]
      [_ (bad! "malformed q case ~s" c)]))
  (define fails (for/list ([c cases] #:when (eq? (cadr c) 'fail)) (car c)))
  (define nbs (cdr (assq 'neighbours L)))
  (unless (equal? (sort (map car nbs) symbol<?) (sort fails symbol<?))
    (bad! "q neighbours must list every fail twin exactly once: ~a" (append (remove* (map car nbs) fails) (remove* fails (map car nbs)))))
  (for ([nb nbs])
    (match nb
      [(list f (? symbol? p)) (unless (let ([c (assq p cases)]) (and c (eq? (cadr c) 'pass))) (bad! "q neighbour of ~a: ~a is not a pass twin" f p))]
      [_ (bad! "malformed q neighbour ~s" nb)]))
  (for ([k (cdr (assq 'known L))])
    (match k
      [(list name (or 'pass 'reject) want (? string?) qir (? list? ps) (? string?))
       (define-values (v rule why) (q-verdict schema qir ps))
       (unless (if (eq? want 'pass) (eq? v 'pass) (rejects-at? (disp-of want) v rule why))
         (bad! "known ~a: q-rules ~a ~a ~s, recorded ~a" name v rule why want))]
      [_ (bad! "malformed q known ~s" k)]))
  (reverse problems))

(define (suite-q gen)
  (define L (read-q-twins))
  (define problems (q-twin-structure L))
  (define (bad! fmt . xs) (set! problems (append problems (list (apply format fmt xs)))))
  (define prelude (cadr (assq 'prelude L)))
  (define schema (q-schema-of prelude))
  (define (shen-of name text)
    (define p (build-path gen (format "q-~a.kx.shen" name)))
    (call-with-output-file p #:exists 'truncate (lambda (o) (write-string prelude o) (newline o) (write-string text o) (newline o)))
    (type-module p gen))
  (define agree 0)
  (for ([c (cdr (assq 'cases L))])
    (match-define (list name role site rest ...) c)
    (define-values (who text qir ps) (if (eq? role 'fail) (apply values rest) (apply values #f rest)))
    (define-values (sv swho n out) (shen-of name text))
    (define-values (qv rule why) (q-verdict schema qir ps))
    (printf "KXQ ~a role=~a shen=~a~a q=~a~a\n" name role sv (if swho (format "/~a" swho) "") qv (if rule (format "/~a" rule) ""))
    (cond
      [(not (memq sv '(pass reject))) (bad! "~a: Shen ~a (not a verdict)~a" name sv (detail sv out))]
      [(not (memq qv '(pass reject))) (bad! "~a: q-rules ~a ~a" name qv why)]
      [(not (eq? sv qv)) (bad! "~a: Shen ~a, q-rules ~a~a" name sv qv (if why (format " (~a: ~a)" rule why) ""))]
      [(and who (not (eq? swho who))) (bad! "~a: Shen rejected in ~a, twin names ~a" name swho who)]
      [else (set! agree (add1 agree))]))
  (for ([k (cdr (assq 'known L))])
    (match-define (list name want qwant text qir ps why) k)
    (define-values (sv swho n out) (shen-of name text))
    (printf "KXQ known-divergence ~a shen=~a (recorded ~a) q=~a\n" name sv want qwant)
    (unless (eq? sv want) (bad! "known ~a: Shen ~a, recorded ~a (re-rule the divergence)" name sv want)))
  (define disp (cdr (assq 'dispositions L)))
  (printf "KXQ twins=~a agree=~a known=~a sites=~a twin-sites=~a\n" (length (cdr (assq 'cases L))) agree
          (length (cdr (assq 'known L))) (length disp) (length (filter (lambda (d) (eq? (list-ref d 3) 'twin)) disp)))
  problems)

;; ---------------------------------------------------------------- KX-full stage b-eff (G2S-03b)
;; effect-sig and protocol-rules (G2-29) are #lang rosette: loaded on demand, as q-rules is.
(define (eff-fn mod name) (dynamic-require (R "compiler" mod) name))
;; Racket's verdict on a twin module: dsl-read reads TEXT; its port forms become records through
;; effect-sig's sir->ports and are judged by check-port-records; then protocol-rules' check-protocol
;; judges TOKENS against those records. (values 'pass #f #f) | (values 'reject RULE REASON) for a
;; diagnostic of either | (values 'error #f MESSAGE) for any other failure (dsl-read included)
(define (eff-verdict text tokens)
  (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                     (values 'reject (hash-ref p 'rule #f) (regexp-replace #rx"^\\[assert\\] " (hash-ref p 'reason "") "")))]
                  [exn:fail? (lambda (e) (values 'error #f (exn-message e)))])
    (define ports (hash-ref ((eff-fn "effect-sig.rkt" 'sir->ports) (eff-port-forms text)) 'ports))
    ((eff-fn "effect-sig.rkt" 'check-port-records) ports)
    ((eff-fn "protocol-rules.rkt" 'check-protocol) tokens ports)
    (values 'pass #f #f)))
(define (eff-forms text) (sir-module-forms (dsl-read (string->bytes/utf-8 text))))
(define (eff-port-forms text) (filter (lambda (f) (and (pair? f) (eq? (car f) 'port))) (eff-forms text)))
;; the emit statements of the module's ops, in source order, as (PORT OP PHASE) token fields
(define (eff-sir-emits text)
  (define (u x) (string-replace (format "~a" x) "-" "_"))
  (define acc '())
  (let walk ([x (filter (lambda (f) (and (pair? f) (eq? (car f) 'op))) (eff-forms text))])
    (match x
      [(list 'emit p o _ (list 'phase ph)) (set! acc (cons (list (u p) (u o) (u ph)) acc))]
      [(? list?) (for-each walk x)]
      [_ (void)]))
  (reverse acc))
(define (eff-token-emits tokens)
  (for/list ([t tokens] #:when (equal? (car t) "emit")) (cdr t)))

;; every rejection site of effect-sig.rkt and protocol-rules.rkt (see lang/shen/kx/eff/twins.rktd)
(define (eff-sites)
  (define (read-mod f) (parameterize ([read-accept-reader #t] [read-accept-lang #t]) (call-with-input-file (R "compiler" f) read)))
  (define (fmt-of x) (match x [(? string? f) f] [(list 'format (? string? f) _ ...) f] [_ #f]))
  (define acc '())
  (define (add! r f) (set! acc (cons (list r f) acc)))
  (define (walk x ph)
    (when (pair? x)
      (match x
        [(list 'module+ 'test _ ...) (void)]
        [(list 'define (list 'needs _ ...) _ ...) (void)]          ; needs' own phase-fail: sited at each needs
        [(list 'fail (? string? r) (? string? f) _ ...) (add! r f)]
        [(list 'sfail (? string? f) _ ...) (add! "sir" f)]
        [(list 'phase-fail (? string? f) _ ...) (add! "effect-phase" f)]
        [(list 'needs _ (app fmt-of (? string? w))) (add! "effect-phase" (format "emit ~~a ~~a at ~a: ~a" (or ph "~a") w))]
        [(list 'error (list 'quote 'protocol) (? string? f) _ ...) (add! "journal-discipline" (string-append "protocol: " f))]
        ;; a case clause of exactly one literal phase names it for the needs sites inside
        [(list (list (? string? p)) body ...) (for ([b body]) (walk b p))]
        [_ (when (list? x) (for ([y x]) (walk y ph)))])))
  (walk (read-mod "effect-sig.rkt") #f)
  (walk (read-mod "protocol-rules.rkt") #f)
  (reverse acc))

(define (read-eff-twins) (call-with-input-file (R "lang" "shen" "kx" "eff" "twins.rktd") read))

;; Shen-free half of suite eff (also run by the test submodule, so `kir` checks it)
(define (eff-twin-structure L)
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (define prelude (cadr (assq 'prelude L)))
  (define (text-of s) (string-append prelude "\n" s))
  (define disp (cdr (assq 'dispositions L)))
  (define cases (cdr (assq 'cases L)))
  (define sites (eff-sites))
  (define keyed (for/list ([d disp]) (list (list-ref d 1) (list-ref d 2))))
  (unless (and (= (length sites) (length (remove-duplicates sites)))
               (= (length keyed) (length (remove-duplicates keyed)))
               (equal? (sort (map (lambda (x) (format "~s" x)) keyed) string<?) (sort (map (lambda (x) (format "~s" x)) sites) string<?)))
    (bad! "eff dispositions do not equal the rejection sites of effect-sig.rkt and protocol-rules.rkt (or a site repeats): missing ~s, extra ~s"
          (remove* keyed sites) (remove* sites keyed)))
  (define (disp-of id) (assq id disp))
  (define (rejects-at? d v rule why) (and d (eq? v 'reject) (equal? rule (list-ref d 1)) (regexp-match? (site-rx (list-ref d 2)) why)))
  (for ([d disp])
    (match d
      [(list id (? string?) (? string?) 'twin)
       (unless (for/or ([c cases]) (and (eq? (cadr c) 'fail) (eq? (caddr c) id))) (bad! "eff site ~a is a twin but has no fail twin" id))]
      [(list id (? string?) (? string?) 'no-schema (? string?)) (void)]
      [_ (bad! "malformed eff disposition ~s" d)]))
  (define (emits-agree! name text tokens)
    (define-values (se te) (with-handlers ([exn:fail? (lambda (e) (values (exn-message e) #f))])
                             (values (eff-sir-emits text) (eff-token-emits tokens))))
    (unless (equal? se te) (bad! "~a: the emit tokens ~s are not the S-IR's emit statements ~s" name te se)))
  (for ([c cases])
    (match c
      [(list name 'pass site (? string? s) (? list? toks))
       (unless (disp-of site) (bad! "~a: unknown site ~a" name site))
       (emits-agree! name (text-of s) toks)
       (define-values (v rule why) (eff-verdict (text-of s) toks))
       (unless (eq? v 'pass) (bad! "~a: pass twin, Racket ~a ~a ~a" name v rule why))]
      [(list name 'fail site (? symbol?) (? string? s) (? list? toks))
       (define d (disp-of site))
       (emits-agree! name (text-of s) toks)
       (cond
         [(not (and d (eq? (list-ref d 3) 'twin))) (bad! "~a: fail twin cites ~a, not a twin site" name site)]
         [else
          (define-values (v rule why) (eff-verdict (text-of s) toks))
          (unless (rejects-at? d v rule why)
            (bad! "~a: fail twin at ~a, Racket ~a ~a ~s (want rule ~a, reason ~s)" name site v rule why (list-ref d 1) (list-ref d 2)))])]
      [_ (bad! "malformed eff case ~s" c)]))
  (define fails (for/list ([c cases] #:when (eq? (cadr c) 'fail)) (car c)))
  (define nbs (cdr (assq 'neighbours L)))
  (unless (equal? (sort (map car nbs) symbol<?) (sort fails symbol<?))
    (bad! "eff neighbours must list every fail twin exactly once: ~a" (append (remove* (map car nbs) fails) (remove* fails (map car nbs)))))
  (for ([nb nbs])
    (match nb
      [(list f (? symbol? p)) (unless (let ([c (assq p cases)]) (and c (eq? (cadr c) 'pass))) (bad! "eff neighbour of ~a: ~a is not a pass twin" f p))]
      [_ (bad! "malformed eff neighbour ~s" nb)]))
  (for ([k (cdr (assq 'known L))])
    (match k
      [(list name (or 'pass 'reject) want (? string? s) (? list? toks) (? string?))
       (emits-agree! name (text-of s) toks)
       (define-values (v rule why) (eff-verdict (text-of s) toks))
       (unless (if (eq? want 'pass) (eq? v 'pass) (rejects-at? (disp-of want) v rule why))
         (bad! "known ~a: Racket ~a ~a ~s, recorded ~a" name v rule why want))]
      [_ (bad! "malformed eff known ~s" k)]))
  (reverse problems))

(define (suite-eff gen)
  (define L (read-eff-twins))
  (define problems (eff-twin-structure L))
  (define (bad! fmt . xs) (set! problems (append problems (list (apply format fmt xs)))))
  (define prelude (cadr (assq 'prelude L)))
  (define (shen-of name text)
    (define p (build-path gen (format "eff-~a.kx.shen" name)))
    (call-with-output-file p #:exists 'truncate (lambda (o) (write-string prelude o) (newline o) (write-string text o) (newline o)))
    (type-module p gen))
  (define agree 0)
  (for ([c (cdr (assq 'cases L))])
    (match-define (list name role site rest ...) c)
    (define-values (who text toks) (if (eq? role 'fail) (apply values rest) (apply values #f rest)))
    (define-values (sv swho n out) (shen-of name text))
    (define-values (rv rule why) (eff-verdict (string-append prelude "\n" text) toks))
    (printf "KXE ~a role=~a shen=~a~a racket=~a~a\n" name role sv (if swho (format "/~a" swho) "") rv (if rule (format "/~a" rule) ""))
    (cond
      [(not (memq sv '(pass reject))) (bad! "~a: Shen ~a (not a verdict)~a" name sv (detail sv out))]
      [(not (memq rv '(pass reject))) (bad! "~a: Racket ~a ~a" name rv why)]
      [(not (eq? sv rv)) (bad! "~a: Shen ~a, Racket ~a~a" name sv rv (if why (format " (~a: ~a)" rule why) ""))]
      [(and who (not (eq? swho who))) (bad! "~a: Shen rejected in ~a, twin names ~a" name swho who)]
      [else (set! agree (add1 agree))]))
  (for ([k (cdr (assq 'known L))])
    (match-define (list name want rwant text toks why) k)
    (define-values (sv swho n out) (shen-of name text))
    (printf "KXE known-divergence ~a shen=~a~a (recorded ~a) racket=~a\n" name sv (if swho (format "/~a" swho) "") want rwant)
    (unless (eq? sv want) (bad! "known ~a: Shen ~a, recorded ~a (re-rule the divergence)" name sv want)))
  (define disp (cdr (assq 'dispositions L)))
  (printf "KXE twins=~a agree=~a known=~a sites=~a twin-sites=~a\n" (length (cdr (assq 'cases L))) agree
          (length (cdr (assq 'known L))) (length disp) (length (filter (lambda (d) (eq? (list-ref d 3) 'twin)) disp)))
  problems)

;; ---------------------------------------------------------------- KX-full stage b-op (G2S-03b)
;; op-elab (G2-34) requires q-rules and effect-sig (#lang rosette): loaded on demand, as they are.
(define (op-elab-fn name) (dynamic-require (R "compiler" "lang" "op-elab.rkt") name))
;; op-elab's verdict on a twin module: dsl-read reads TEXT and op-elab's op-check-forms elaborates and
;; judges every op of it (collect-decls with effect-sig's check-port-records, the op machine, every
;; flag valuation, check-protocol on every path). (values 'pass #f #f) | (values 'reject RULE REASON)
;; for a diagnostic | (values 'error #f MESSAGE) for any other failure (dsl-read included)
(define (op-verdict text)
  (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                     (values 'reject (hash-ref p 'rule #f) (regexp-replace #rx"^\\[assert\\] " (hash-ref p 'reason "") "")))]
                  [exn:fail? (lambda (e) (values 'error #f (exn-message e)))])
    ((op-elab-fn 'op-check-forms) (sir-module-forms (dsl-read (string->bytes/utf-8 text))))
    (values 'pass #f #f)))

;; every rejection site of op-elab.rkt: (RULE FORMAT) for (reject RULE FORMAT ...), and for each
;; (stop WHY ...) node the site ("respond" "~a: WHY (dry=~a)") of the reject that reaches it (the
;; carrier (reject "respond" "~a: ~a (dry=~a)" ...) itself is not a site). A (RULE FORMAT) pair that
;; occurs more than once in the source is one site.
(define (op-sites)
  (define m (parameterize ([read-accept-reader #t] [read-accept-lang #t])
              (call-with-input-file (R "compiler" "lang" "op-elab.rkt") read)))
  (define acc '())
  (define (add! r f) (unless (member (list r f) acc) (set! acc (cons (list r f) acc))))
  (let walk ([x m])
    (when (pair? x)
      (match x
        [(list 'module+ 'test _ ...) (void)]
        [(list 'define (list 'reject _ ...) _ ...) (void)]
        [(list 'reject "respond" "~a: ~a (dry=~a)" _ ...) (void)]
        [(list 'reject (? string? r) (? string? f) _ ...) (add! r f)]
        [(list 'stop (? string? why) _ ...) (add! "respond" (format "~~a: ~a (dry=~~a)" why))]
        [_ (when (list? x) (for-each walk x))])))
  (reverse acc))

(define (read-op-twins) (call-with-input-file (R "lang" "shen" "kx" "op" "twins.rktd") read))

;; Shen-free half of suite op (also run by the test submodule, so `kir` checks it)
(define (op-twin-structure L)
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (define prelude (cadr (assq 'prelude L)))
  (define (text-of s) (string-append prelude "\n" s))
  (define disp (cdr (assq 'dispositions L)))
  (define cases (cdr (assq 'cases L)))
  (define sites (op-sites))
  (define keyed (for/list ([d disp]) (list (list-ref d 1) (list-ref d 2))))
  (unless (and (= (length keyed) (length (remove-duplicates keyed)))
               (equal? (sort (map (lambda (x) (format "~s" x)) keyed) string<?) (sort (map (lambda (x) (format "~s" x)) sites) string<?)))
    (bad! "op dispositions do not equal the rejection sites of op-elab.rkt (or a site repeats): missing ~s, extra ~s"
          (remove* keyed sites) (remove* sites keyed)))
  (define (disp-of id) (assq id disp))
  (define (rejects-at? d v rule why) (and d (eq? v 'reject) (equal? rule (list-ref d 1)) (regexp-match? (site-rx (list-ref d 2)) why)))
  (for ([d disp])
    (match d
      [(list id (? string?) (? string?) 'twin)
       (unless (for/or ([c cases]) (and (eq? (cadr c) 'fail) (eq? (caddr c) id))) (bad! "op site ~a is a twin but has no fail twin" id))]
      [(list id (? string?) (? string?) 'no-schema (? string?)) (void)]
      [_ (bad! "malformed op disposition ~s" d)]))
  (for ([c cases])
    (match c
      [(list name 'pass site (? string? s))
       (unless (disp-of site) (bad! "~a: unknown site ~a" name site))
       (define-values (v rule why) (op-verdict (text-of s)))
       (unless (eq? v 'pass) (bad! "~a: pass twin, op-elab ~a ~a ~a" name v rule why))]
      [(list name 'fail site (? symbol?) (? string? s) (? string? inner) ...)
       (define d (disp-of site))
       (cond
         [(not (and d (eq? (list-ref d 3) 'twin))) (bad! "~a: fail twin cites ~a, not a twin site" name site)]
         [else
          (define-values (v rule why) (op-verdict (text-of s)))
          ;; a wrapper site (err-cooccur "~a: ~a", phase "~a: ~a on ~s") also names the inner format
          (unless (and (rejects-at? d v rule why) (for/and ([i inner]) (regexp-match? (regexp (regexp-quote i)) why)))
            (bad! "~a: fail twin at ~a, op-elab ~a ~a ~s (want rule ~a, reason ~s~a)" name site v rule why (list-ref d 1) (list-ref d 2)
                  (if (null? inner) "" (format " containing ~s" inner))))])]
      [_ (bad! "malformed op case ~s" c)]))
  (define fails (for/list ([c cases] #:when (eq? (cadr c) 'fail)) (car c)))
  (define nbs (cdr (assq 'neighbours L)))
  (unless (equal? (sort (map car nbs) symbol<?) (sort fails symbol<?))
    (bad! "op neighbours must list every fail twin exactly once: ~a" (append (remove* (map car nbs) fails) (remove* fails (map car nbs)))))
  (for ([nb nbs])
    (match nb
      [(list f (? symbol? p)) (unless (let ([c (assq p cases)]) (and c (eq? (cadr c) 'pass))) (bad! "op neighbour of ~a: ~a is not a pass twin" f p))]
      [_ (bad! "malformed op neighbour ~s" nb)]))
  (for ([k (cdr (assq 'known L))])
    (match k
      [(list name (or 'pass 'reject) want (? string? s) (? string?))
       (define-values (v rule why) (op-verdict (text-of s)))
       (unless (if (eq? want 'pass) (eq? v 'pass) (rejects-at? (disp-of want) v rule why))
         (bad! "known ~a: op-elab ~a ~a ~s, recorded ~a" name v rule why want))]
      [_ (bad! "malformed op known ~s" k)]))
  (reverse problems))

;; The eff twins' hand-translated token programs (suite eff, stage b-eff: "until op-elab elaborates DSL
;; ops; stage b-op") against op-elab's elaboration of the same module. The eff prelude declares no
;; errors, so the declarations EFF-DECLS are appended for op-elab only (Shen and suite eff never see
;; them). Per eff case and known divergence, op-elab's op-programs-forms gives every token program
;; of the op over every flag valuation and dry value, without the phase judgment (so a fail twin's
;; program is elaborated too); the hand program must be one of them, transaction names compared up to
;; renaming (op-elab numbers them tx1.., the hand programs t1..) and op-elab's own (sql-snapshot) and
;; (lock L) tokens dropped, as op-elab drops them before check-protocol. A case op-elab rejects while
;; elaborating (a port record rule of effect-sig, an op-elab rule) has no program: it is counted, not
;; compared. -> (values problems compared skipped-names)
(define eff-decls "(http-error rejected (status 400))
(sql-errors rejected (dup-key fk-missing not-null out-of-range too-long bad-string bad-date))")
(define (eff-tokens-vs-op-elab eL)
  (define prelude (cadr (assq 'prelude eL)))
  (define (norm prog)
    (define names (make-hash))
    (define (tx-name t) (hash-ref! names t (lambda () (format "T~a" (add1 (hash-count names))))))
    (for/list ([t prog] #:unless (member (car t) '("sql-snapshot" "lock" sql-snapshot lock)))
      (match t
        [(list (or 'emit "emit") p o ph) (list "emit" p o ph)]
        [(list (and k (or 'sql-begin 'sql-commit 'sql-rollback "sql-begin" "sql-commit" "sql-rollback")) x)
         (list (format "~a" k) (tx-name x))]
        [(list k x) (list (format "~a" k) x)]
        [_ t])))
  (define problems '())
  (define compared 0)
  (define skipped '())
  (define entries
    (append (for/list ([c (cdr (assq 'cases eL))])
              (match c [(list name 'pass _ s toks) (list name s toks)] [(list name 'fail _ _ s toks) (list name s toks)]))
            (for/list ([k (cdr (assq 'known eL))]) (match k [(list name _ _ s toks _) (list name s toks)]))))
  (for ([e entries])
    (match-define (list name s toks) e)
    (define text (string-append prelude "\n" eff-decls "\n" s))
    (define progs
      (with-handlers ([exn:diagnostic? (lambda (x) #f)]
                      [exn:fail? (lambda (x) (set! problems (cons (format "eff ~a: op-elab error ~a" name (exn-message x)) problems)) #f)])
        (append-map cdr ((op-elab-fn 'op-programs-forms) (sir-module-forms (dsl-read (string->bytes/utf-8 text)))))))
    (cond
      [(not progs) (set! skipped (cons name skipped))]
      [(member (norm toks) (map norm progs)) (set! compared (add1 compared))]
      [else (set! problems (cons (format "eff ~a: the hand token program ~s is not one op-elab elaborates: ~s" name toks progs) problems))]))
  (values (reverse problems) compared (reverse skipped)))

;; eff-not-elaborated (RATIFY "Orchestrator rulings after W5", owner G2S-07): the eff cases op-elab
;; cannot elaborate (effect-sig's port-record rules or op-elab reject before any program exists) are
;; pinned exactly, and every other case is compared: compared = total - pinned. A new eff case that
;; op-elab cannot elaborate, or a pinned one it now elaborates, is red until this list is re-ruled.
(define eff-not-elaborated-pinned
  '(noport-fail noop-fail sp-notx-fail em08-fail kind-missing-fail kind-bad-fail em03-fail em09-fail
    guard-post-fail em10-fail k-sync-missing k-em03-unused))
(define (eff-entry-count eL) (+ (length (cdr (assq 'cases eL))) (length (cdr (assq 'known eL)))))
(define (eff-not-elaborated-problems eL compared skipped)
  (append
   (if (equal? skipped eff-not-elaborated-pinned) '()
       (list (format "eff-not-elaborated: op-elab skipped ~s, pinned ~s (missing ~s, extra ~s)" skipped eff-not-elaborated-pinned
                     (remove* skipped eff-not-elaborated-pinned) (remove* eff-not-elaborated-pinned skipped))))
   (if (= compared (- (eff-entry-count eL) (length eff-not-elaborated-pinned))) '()
       (list (format "eff-not-elaborated: compared ~a, want total ~a - pinned ~a" compared (eff-entry-count eL) (length eff-not-elaborated-pinned))))))

(define (suite-op gen)
  (define L (read-op-twins))
  (define-values (eps ecmp eskip) (eff-tokens-vs-op-elab (read-eff-twins)))
  (printf "KXO eff-tokens compared=~a not-elaborated=~a ~a\n" ecmp (length eskip) eskip)
  (define problems (append (op-twin-structure L) eps (eff-not-elaborated-problems (read-eff-twins) ecmp eskip)))
  (define (bad! fmt . xs) (set! problems (append problems (list (apply format fmt xs)))))
  (define prelude (cadr (assq 'prelude L)))
  (define (shen-of name text)
    (define p (build-path gen (format "op-~a.kx.shen" name)))
    (call-with-output-file p #:exists 'truncate (lambda (o) (write-string prelude o) (newline o) (write-string text o) (newline o)))
    (type-module p gen))
  (define agree 0)
  (for ([c (cdr (assq 'cases L))])
    (match-define (list name role site rest ...) c)
    (define-values (who text) (if (eq? role 'fail) (values (car rest) (cadr rest)) (values #f (car rest))))
    (define-values (sv swho n out) (shen-of name text))
    (define-values (rv rule why) (op-verdict (string-append prelude "\n" text)))
    (printf "KXO ~a role=~a shen=~a~a racket=~a~a\n" name role sv (if swho (format "/~a" swho) "") rv (if rule (format "/~a" rule) ""))
    (cond
      [(not (memq sv '(pass reject))) (bad! "~a: Shen ~a (not a verdict)~a" name sv (detail sv out))]
      [(not (memq rv '(pass reject))) (bad! "~a: Racket ~a ~a" name rv why)]
      [(not (eq? sv rv)) (bad! "~a: Shen ~a, Racket ~a~a" name sv rv (if why (format " (~a: ~a)" rule why) ""))]
      [(and who (not (eq? swho who))) (bad! "~a: Shen rejected in ~a, twin names ~a" name swho who)]
      [else (set! agree (add1 agree))]))
  (for ([k (cdr (assq 'known L))])
    (match-define (list name want rwant text why) k)
    (define-values (sv swho n out) (shen-of name text))
    (printf "KXO known-divergence ~a shen=~a~a (recorded ~a) racket=~a\n" name sv (if swho (format "/~a" swho) "") want rwant)
    (unless (eq? sv want) (bad! "known ~a: Shen ~a, recorded ~a (re-rule the divergence)" name sv want)))
  (define disp (cdr (assq 'dispositions L)))
  (printf "KXO twins=~a agree=~a known=~a sites=~a twin-sites=~a\n" (length (cdr (assq 'cases L))) agree
          (length (cdr (assq 'known L))) (length disp) (length (filter (lambda (d) (eq? (list-ref d 3) 'twin)) disp)))
  problems)

;; ---------------------------------------------------------------- value differentials
(define i64-lo (- (expt 2 63))) (define i64-hi (sub1 (expt 2 63)))
(define (int64-values)
  (remove-duplicates
   (append* (for/list ([b (list 0 1 2 31 32 52 53 60 61 62 63)])
              (define x (expt 2 b))
              (list x (sub1 x) (add1 x) (- x) (- (sub1 x)) (- (add1 x)))))))
(define (in64 n) (<= i64-lo n i64-hi))
(define (int64-cases)
  (define vs (filter in64 (int64-values)))
  (define picks (filter in64 (list 0 1 -1 (expt 2 31) (sub1 (expt 2 31)) (expt 2 61) (sub1 (expt 2 61)) (- (expt 2 61))
                                   (- 1 (expt 2 61)) (expt 2 62) i64-hi i64-lo (- i64-hi 50) 50 (expt 2 32) (- (expt 2 32)))))
  (append
   (for/list ([a vs]) (list (format "(k.to-string (i64 ~s))" (number->string a)) (number->string a)))
   (for*/list ([a picks] [b picks] [op '(add sub)])
     (define r ((if (eq? op 'add) + -) a b))
     (list (format "(trap-error (k.to-string (k.~a (i64 ~s) (i64 ~s))) (/. E \"RANGE\"))" op (number->string a) (number->string b))
           (if (in64 r) (number->string r) "RANGE")))
   (for*/list ([a picks] [b picks] [op '(lt le eq gt ge ne)])
     (define r (case op [(lt) (< a b)] [(le) (<= a b)] [(eq) (= a b)] [(gt) (> a b)] [(ge) (>= a b)] [(ne) (not (= a b))]))
     (list (format "(str (k.~a (i64 ~s) (i64 ~s)))" op (number->string a) (number->string b)) (if r "true" "false")))
   (for/list ([s '("" "-0" "01" "+1" "1a" "9223372036854775808" "-9223372036854775809")])
     (list (format "(trap-error (k.to-string (i64 ~s)) (/. E \"REJECT\"))" s) "REJECT"))))

(define (text-cases)
  (define ss (list "" "a" "abc  " "\u00e9t\u00e9 " "a\u20acb" "\U1F600x " "  pad\t" "\u00ff\u00ff"))
  (append
   (for/list ([s ss])
     (define bs (string->bytes/utf-8 s))
     (define trail (let loop ([i (sub1 (bytes-length bs))] [n 0]) (if (and (>= i 0) (= (bytes-ref bs i) 32)) (loop (sub1 i) (add1 n)) n)))
     (define mx (for/fold ([m 0]) ([c s]) (max m (char->integer c))))
     (list (format "(make-string \"~~A\" (k.txt-attrs ~a))" (shen-str s)) (format "[~a ~a ~a ~a]" (string-length s) (bytes-length bs) trail mx)))
   (for*/list ([s '("7" "12345" "")] [n '(0 3 4)] [p '("0" "ab")])
     (define bs (string->bytes/utf-8 s)) (define pb (string->bytes/utf-8 p))
     (define need (- n (bytes-length bs)))
     (define pad (if (<= need 0) #"" (subbytes (apply bytes-append (for/list ([i (in-range (add1 need))]) pb)) 0 need)))
     (list (format "(k.pad-left-nontrunc ~a ~a ~a)" (shen-str s) n (shen-str p)) (bytes->string/utf-8 (bytes-append pad bs))))
   (for/list ([s '("  a b \t" "\n\rx\u0000" "" "   ")])
     (define ws '(32 9 10 13 0 11))
     (define bs (bytes->list (string->bytes/utf-8 s)))
     (define (drop l) (dropf l (lambda (b) (memv b ws))))
     (list (format "(k.trim ~a)" (shen-str s)) (bytes->string/utf-8 (list->bytes (reverse (drop (reverse (drop bs))))))))))

;; a Shen string literal: control characters as c#N; (Shen strings have no backslash escapes)
(define (shen-str s)
  (string-append "\"" (apply string-append (for/list ([c s]) (if (or (< (char->integer c) 32) (memv c '(#\" #\~)))
                                                               (format "c#~a;" (char->integer c)) (string c)))) "\""))
(define (value-diff name cases files)
  (define tmp (make-temporary-file "g2s-diff-~a.shen"))
  (define marks (for/list ([i (in-range (length cases))]) (format "@@~a@@" i)))
  (call-with-output-file tmp #:exists 'truncate
    (lambda (o)
      (for ([c cases] [m marks])
        (fprintf o "(do (pr ~s (stoutput)) (pr ~a (stoutput)) (pr ~s (stoutput)) (nl))\n" (string-append "S" m) (car c) (string-append "E" m)))))
  (define-values (v who out)
    (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) files)
                      (list "-l" (path->string tmp)))))
  (define problems
    (for/list ([c cases] [m marks]
               #:unless (let ([r (regexp-match (pregexp (string-append (regexp-quote (string-append "S" m)) "(.*?)" (regexp-quote (string-append "E" m)))) out)])
                          (and r (equal? (cadr r) (cadr c)))))
      (define r (regexp-match (pregexp (string-append (regexp-quote (string-append "S" m)) "(.*?)" (regexp-quote (string-append "E" m)))) out))
      (format "~a: ~a => Shen ~s, Racket ~s" name (car c) (and r (cadr r)) (cadr c))))
  (printf "~a cases=~a mismatches=~a\n" name (length cases) (length problems))
  (if (eq? v 'pass) problems
      (cons (format "~a: shen run ~a\n~a" name v (tail-lines out 10)) problems)))

;; ---------------------------------------------------------------- printer differential
;; the Racket printer is dsl-read.rkt's sir->string (G2S-04a), over sir-canonical
(define (unbracket x) (cond [(bracket? x) (map unbracket (bracket-items x))] [(pair? x) (map unbracket x)] [else x]))
(define (no-braces? x) (cond [(pair? x) (andmap no-braces? x)] [(bracket? x) (andmap no-braces? (bracket-items x))]
                             [else (not (memq x '(|{| |}|)))]))

(define (suite-printer gen)
  (define t (read-table))
  ;; forms of the prelude, every case and the C7 fixture; defn signatures ({ ... }) are read by
  ;; Shen as type syntax, not data, so forms containing braces are excluded (G-READ, G2S-04a,
  ;; compares whole modules through both readers)
  (define srcs (append (list (R "lang" "shen" "kx" "prelude.kx.shen") (R "lang" "shen" "kx" "c7-k12.kx.shen"))
                       (for/list ([f (sort (map path->string (directory-list (R "lang" "shen" "kx" "cases"))) string<?)]) (R "lang" "shen" "kx" "cases" f))))
  (define forms (filter no-braces? (append-map (lambda (p) (read-shen-forms (file->bytes p))) srcs)))
  (define tmp (make-temporary-file "g2s-print-~a.shen"))
  (call-with-output-file tmp #:exists 'truncate
    (lambda (o) (for ([p srcs]) (for ([f (read-shen-forms (file->bytes p))] #:when (no-braces? f))
                                  (fprintf o "(g2s-print ~a)\n" (shen-text f))))))
  (define-values (v who out)
    (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) kernel-files)
                      (list "-l" (path->string tmp)))))
  (define shen-lines (for/list ([l (string-split out "\n")] #:when (regexp-match? #rx"^SIR " l)) (substring l 4)))
  (define racket-lines (for/list ([f forms]) (sir->string (sir-canonical t (unbracket f)))))
  (define mism (for/list ([a shen-lines] [b racket-lines] [i (in-naturals)] #:unless (equal? a b)) (format "printer form ~a:\n  shen   ~a\n  racket ~a" i a b)))
  (printf "printer forms=~a shen-lines=~a mismatches=~a\n" (length racket-lines) (length shen-lines) (length mism))
  (append (if (= (length shen-lines) (length racket-lines)) '() (list (format "printer: ~a Shen lines for ~a forms" (length shen-lines) (length racket-lines))))
          (take mism (min 5 (length mism)))
          (if (eq? v 'pass) '() (list (format "printer: shen run ~a\n~a" v (tail-lines out 10))))))
;; re-emit a read form as Shen source text (brackets kept as brackets)
(define (shen-text x)
  (cond [(bracket? x) (string-append "[" (string-join (map shen-text (bracket-items x)) " ") "]")]
        [(null? x) "()"]
        [(pair? x) (string-append "(" (string-join (map shen-text x) " ") ")")]
        [(string? x) (string-append "\"" x "\"")]
        [else (format "~a" x)]))

(define (suite-sound gen)
  (define o (open-output-string))
  (define-values (n wf fails skips vac killed live)
    (check-files (for/list ([f '("values.shen" "terms.shen")]) (kernel-path f)) '() #:out o))
  (display (get-output-string o))
  ;; WF also over the generated files (lang/shen/gen/* at check time): the call schemata and the
  ;; per-module instances of the prelude and the C7 fixture
  (define-values (pp1 dp1) (write-decls (read-table) (R "lang" "shen" "kx" "prelude.kx.shen") gen))
  (define-values (pp2 dp2) (write-decls (read-table) (R "lang" "shen" "kx" "c7-k12.kx.shen") gen))
  (define gfiles (list (build-path gen "g2s-kernel-schemata.shen") dp1 dp2))
  (define grules (append-map (lambda (f) (parse-datatypes (file->bytes f))) gfiles))
  (define gwf (wf-check grules))
  (printf "kernel-sound WF over generated files: rules=~a wf-errors=~a\n" (length grules) (length gwf))
  (for ([e gwf]) (printf "WF-FAIL ~a\n" e))
  (if (and (zero? wf) (zero? fails) (zero? skips) (zero? vac) (null? live) (positive? killed) (null? gwf) (positive? (length grules))) '()
      (list (format "kernel-sound red: wf=~a fail=~a skip=~a vacuous=~a ks1-survivors=~a generated-wf=~a" wf fails skips vac (length live) (length gwf)))))

(define (suite-version)
  (define-values (v who out) (run-shen (list "-e" "(version)") #:timeout 120))
  (if (regexp-match? #rx"43[.]7" out) '() (list (format "shen (version) is not 43.7: ~a (G2S-R3: never evidence)" (string-trim out)))))

;; ---------------------------------------------------------------- G-READ (G2S-04a)
;; every synthetic module: the M1a examples, the closed KX fixtures, the reader-edge module, the KX
;; prelude, and the prelude with each KX case (and the known case) appended, as suite kx composes them
(define (gread-modules gen)
  (append
   (for/list ([f '("specs/c7-shaped.g2s.shen" "lang/shen/kx/doc/c5-list.g2s.shen" "lang/shen/kx/gread/edge.g2s.shen"
                   "lang/shen/kx/gread/ledger-core.g2s.shen" "specs/ledger.g2s.shen" "specs/typed-rp.g2s.shen" "lang/shen/kx/c7-k12.kx.shen" "lang/shen/kx/c5-list.kx.shen" "lang/shen/kx/c5-probe.kx.shen"
                   "lang/shen/kx/prelude.kx.shen")])
     (cons f (apply R (string-split f "/"))))
   (for/list ([c (cdr (assq 'known (read-labels)))])
     (cons (format "kx/known/~a" (car c)) (case-module (symbol->string (car c)) gen "known")))
   (for/list ([f (sort (map path->string (directory-list (R "lang" "shen" "kx" "cases"))) string<?)]
              #:when (regexp-match? #rx"[.]kx[.]shen$" f))
     (define n (regexp-replace #rx"[.]kx[.]shen$" f ""))
     (cons (format "kx/cases/~a" n) (case-module n gen)))))

;; the Shen reader over one module: (values 'ok lines) | (values 'unknown reason)
(define (shen-sir path props)
  (define-values (v who out)
    (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) '("printer.shen" "forms.shen" "sir.shen"))
                      (list "-l" (path->string props) "-e" "(g2s.sir-begin)" "-l" (path->string path) "-e" "(g2s.sir-end)"))
              #:timeout 300))
  (define lines (for/list ([l (string-split out "\n")] #:when (regexp-match? #rx"^SIR " l)) (substring l 4)))
  (define end (regexp-match #rx"(?m:^SIR-END ([0-9]+)$)" out))
  (cond [(not (eq? v 'pass)) (values 'unknown (format "Shen leg ~a\n~a" v (tail-lines out 6)))]
        [(not (and end (= (string->number (cadr end)) (length lines))))
         (values 'unknown (format "Shen leg framing: ~a SIR lines, end ~a" (length lines) (and end (cadr end))))]
        [else (values 'ok lines)]))
;; the Racket reader over one module: (values 'ok lines sha) | (values 'error message sha)
(define (racket-sir path)
  (define sha (bytes->hex-string (sha256-bytes (file->bytes path))))
  (with-handlers ([exn:fail:dsl-read? (lambda (e) (values 'error (exn-message e) sha))])
    (define m (dsl-read-file path))
    (values 'ok (sir-module-lines m) (sir-module-sha256 m))))

(define (gread-once mods props)
  (for/list ([m mods])
    (define-values (rk rl sha) (racket-sir (cdr m)))
    (define-values (sk sl) (shen-sir (cdr m) props))
    (list (car m) sha rk rl sk sl)))
(define (gread-verdict r)
  (match r
    [(list _ _ 'ok rl 'ok sl) (if (equal? rl sl) 'green 'red)]
    [(list _ _ 'error _ 'ok _) 'red]                           ; one reader rejects what the other reads
    [_ 'unknown]))
(define (first-diff a b)
  (for/first ([x (in-sequences a (in-cycle (list #f)))] [y (in-sequences b (in-cycle (list #f)))] [i (in-naturals)]
              #:unless (equal? x y))
    (define (cut z) (if (and z (> (string-length z) 300)) (string-append (substring z 0 300) " ...") z))
    (format "form ~a:\n  dsl-read ~a\n  sir.shen ~a" i (cut x) (cut y))))

(define (suite-gread gen)
  (define props (build-path gen "g2s-sir-props.shen"))
  (call-with-output-file props #:exists 'truncate (lambda (o) (display (sir-props-text (read-table)) o)))
  (define mods (gread-modules gen))
  (define run1 (gread-once mods props))
  (define run2 (gread-once mods props))
  (define problems '())
  (define (bad! fmt . xs) (set! problems (cons (apply format fmt xs) problems)))
  (define counts (make-hasheq))
  (for ([r1 run1] [r2 run2])
    (define v (cond [(not (equal? r1 r2)) 'red] [else (gread-verdict r1)]))
    (hash-update! counts v add1 0)
    (match-define (list label sha rk rl sk sl) r1)
    (printf "GREAD ~a sha256=~a forms=~a verdict=~a~a\n" label sha (if (eq? rk 'ok) (length rl) "-") v
            (if (equal? r1 r2) "" " (the two runs differ)"))
    (unless (eq? v 'green)
      (bad! "G-READ ~a ~a: ~a" label v
            (cond [(not (equal? r1 r2)) "the two runs differ (nondeterministic)"]
                  [(and (eq? rk 'ok) (eq? sk 'ok)) (first-diff rl sl)]
                  [(eq? rk 'error) (format "~a; Shen ~a" rl (if (eq? sk 'ok) "reads it" sl))]
                  [else sl]))))
  (define (lines f) (length (file->lines (apply R (string-split f "/")))))
  (define sizes (for/list ([f '("compiler/lang/dsl-read.rkt" "lang/shen/kernel/sir.shen" "lang/shen/kernel/printer.shen")]) (cons f (lines f))))
  (define pair (apply + (map cdr sizes)))
  (printf "GREAD modules=~a green=~a red=~a unknown=~a runs=2\n" (length mods)
          (hash-ref counts 'green 0) (hash-ref counts 'red 0) (hash-ref counts 'unknown 0))
  (printf "GREAD size ~a pair=~a trigger=2500 (G2S-DESIGN §8.1 R3): ~a\n"
          (string-join (for/list ([s sizes]) (format "~a=~a" (car s) (cdr s))) " ") pair
          (if (> pair 2500) "ABOVE (Reuben decides on degrading to one reader)" "below"))
  (reverse problems))

;; ---------------------------------------------------------------- bridge (G2S-04a, SB-1..3)
;; live runs judged by shen-bridge.rkt's verdict-of; each control states the run's premise (the exit
;; code it must show) and the verdict it must get
(define (suite-bridge gen)
  (define te (build-path gen "sb1-type-error.shen"))
  (define mi (build-path gen "sb2-max-inferences.shen"))
  (with-output-to-file te #:exists 'truncate (lambda () (display "(define f {number --> string} X -> X)\n")))
  (with-output-to-file mi #:exists 'truncate
    (lambda () (display "(datatype t1\n  X : number;\n  ____\n  X : t1;)\n(define h {number --> t1} X -> X)\n")))
  (define (live id args want-code want-v)
    (define s (nonce))
    (define-values (code out) (run-bounded (shen-bin) (cons "eval" (args s)) 120))
    (define-values (v who) (verdict-of code out s))
    (printf "BRIDGE ~a exit=~a verdict=~a (want exit=~a verdict=~a)\n" id code v (or want-code "any") want-v)
    (cond [(and want-code (not (eqv? code want-code))) (list (format "~a: premise not met: exit ~a\n~a" id code (tail-lines out 6)))]
          [(not (eq? v want-v)) (list (format "~a: verdict ~a, want ~a\n~a" id v want-v (tail-lines out 6)))]
          [else '()]))
  (append
   ;; SB-1: a type error trapped at load: exit 0 and this run's sentinel printed, yet never pass
   (live "SB-1" (lambda (s) (list "-e" "(tc +)" "-e" (format "(trap-error (load ~s) (/. E (pr (error-to-string E))))" (path->string te))
                                  "-e" (format "(print ~a)" s)))
         0 'reject)
   ;; SB-2: an exhausted inference budget is UNKNOWN
   (live "SB-2" (lambda (s) (list "-e" "(tc +)" "-e" "(maxinferences 100)" "-l" (path->string mi) "-e" (format "(print ~a)" s)))
         #f 'unknown)
   ;; SB-3: exit 0 without this run's sentinel (a stale one is printed instead) is never pass
   (live "SB-3" (lambda (s) (list "-e" "(print g2s-sentinel-0-0)")) 0 'error)))

;; ---------------------------------------------------------------- core (G2S-04b)
;; dsl-read's S-IR -> typed core. (1) The ledger fixture's machine core, parsed by kir-sig, equals
;; kir-sig's parse of specs/ledger.json with the type slots erased (the fixture types its fields, the
;; JSON gives min/max; kir-sig erases both to the same bounds), and its transition rows equal
;; ledger.json's exactly. (2) Every defn of every G-READ module has a verdict, covered or rejected,
;; equal to core-expected; every covered defn's words use only + - = != <= > and if (re-checked
;; here). (3) The must-fails (RD-4, RD-5, DV-1) are rejected with their reason and their pass
;; neighbours are accepted.
(define core-expected
  '((covered next-seq next-pseq has-sub sub-or-zero has-text pick inc1 ok fit8)
    (rejected (pick2 "max2 has no K-IR availability") (pick3 "max2 has no K-IR availability")
              (pick4 "max2 has no K-IR availability") (bad "[+] has no K-IR availability")
              (g1 "k[.]in[?] has no K-IR availability") (unk "k[.]fits[?] needs an int type"))))
(define core-controls          ; (id module-text want: covered | (rejected RX) | core-ok | (no-core RX))
  '(("RD-4" "(defn f {(option i64) --> i64} [some M] -> M)" (rejected "defn f is not exhaustive [(]RD-4[)]"))
    ("RD-4/guard" "(defn f {i64 --> i64} N -> 1 where (gt N 0))" (rejected "defn f is not exhaustive [(]RD-4[)]"))
    ("RD-4/nested" "(defn f {(option (option i64)) --> i64} [none] -> 0 [some [none]] -> 1)" (rejected "defn f is not exhaustive [(]RD-4[)]"))
    ("RD-4/pass" "(defn f {(option (option i64)) --> i64} [none] -> 0 [some [none]] -> 1 [some [some M]] -> M)" covered)
    ("RD-5" "(defn f {i64 --> i64} N -> (g N))\n(defn g {i64 --> i64} N -> (f N))" (rejected "defn call cycle f -> g -> f [(]RD-5[)]"))
    ("RD-5/self" "(defn f {i64 --> i64} N -> (f N))" (rejected "defn call cycle f -> f [(]RD-5[)]"))
    ("RD-5/pass" "(defn g {i64 --> i64} N -> (add N 1))\n(defn f {i64 --> i64} N -> (g (g N)))" covered)
    ("DV-1" "(defn half {i64 --> i64} N -> (div N 2))\n(op o (body (let x (half 4)) (respond 200 x)))" (no-core "defn half rejected: dsl-read: div has no K-IR availability"))
    ("OPQ-1" "(type t (text (len 9 char) utf8mb4 utf8mb4_bin))\n(defn f {(option t) --> i64} [some X] -> (add X 1) [none] -> 0)" (rejected "X has a type with no words"))
    ("DV-1/pass" "(defn twice {i64 --> i64} N -> (add N N))\n(op o (body (let x (twice 4)) (respond 200 x)))" core-ok)))
(define (sig-erased s)
  (define (port p) (struct-copy sig-port p [type #f]))
  (struct-copy sig s [types (hasheq)] [fields (for/list ([f (sig-fields s)]) (struct-copy sig-field f [type #f]))]
               [selector (port (sig-selector s))] [inputs (map port (sig-inputs s))] [outputs (map port (sig-outputs s))]))
(define (core-words-ok? ws)
  (for/and ([w ws]) (let ok? ([x w]) (match x [(cons (? string? h) a) (and (member h '("+" "-" "=" "!=" "<=" ">" "and" "if")) (andmap ok? a))]
                                       [(? exact-nonnegative-integer?) (<= x (sub1 (expt 2 63)))] [(? boolean?) #t] [(? string?) #t] [_ #f]))))
(define (suite-core gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  ;; (1) the ledger
  (define fx (R "lang" "shen" "kx" "gread" "ledger-core.g2s.shen"))
  (with-handlers ([exn:fail? (lambda (e) (bad! "ledger core: ~a" (exn-message e)))])
    (define m (dsl-read-file fx))
    (for ([d (lint-file fx)]) (bad! "ledger fixture lint: ~a" d))
    (define mc (sir-core-machines (dsl-core m)))
    (define lj (call-with-input-file (R "specs" "ledger.json") read-json))
    (define core (cdr (or (assq 'ledger mc) (error 'core "no machine ledger"))))
    (define sig= (equal? (sig-erased (parse-signature core)) (parse-signature lj)))
    (define rows= (equal? (hash-ref core 'transitions) (hash-ref lj 'transitions)))
    (printf "CORE ledger source=~a sha256=~a sig=~a transitions=~a\n" "lang/shen/kx/gread/ledger-core.g2s.shen"
            (sir-module-sha256 m) (if sig= "equal" "DIFFERENT") (if rows= "equal" "DIFFERENT"))
    (unless (and sig= rows=) (bad! "ledger core differs from kir-sig's parse of specs/ledger.json (sig ~a, transitions ~a)" sig= rows=)))
  ;; (2) every defn of the corpus
  (define cov (cdr (assq 'covered core-expected)))
  (define rej (cdr (assq 'rejected core-expected)))
  (define n-cov 0) (define n-rej 0)
  (for ([mod (gread-modules gen)])
    (define vs (with-handlers ([exn:fail:dsl-read? (lambda (e) (bad! "~a: unreadable: ~a" (car mod) (exn-message e)) '())])
                 (defn-verdicts (dsl-read-file (cdr mod)))))
    (for ([v vs])
      (match v
        [(list n 'covered ws)
         (set! n-cov (add1 n-cov))
         (printf "DEFN ~a ~a covered words=~a\n" (car mod) n (length ws))
         (unless (memq n cov) (bad! "~a: defn ~a covered, expected ~a" (car mod) n (if (assq n rej) "rejected" "no defn")))
         (unless (core-words-ok? ws) (bad! "~a: defn ~a has a word outside + - = != <= > and if" (car mod) n))]
        [(list n 'rejected msg)
         (set! n-rej (add1 n-rej))
         (printf "DEFN ~a ~a rejected ~a\n" (car mod) n msg)
         (define e (assq n rej))
         (unless (and e (regexp-match? (pregexp (cadr e)) msg)) (bad! "~a: defn ~a rejected (~a), expected ~a" (car mod) n msg (if e (cadr e) "covered")))])))
  (printf "CORE defns: covered=~a rejected=~a\n" n-cov n-rej)
  ;; (3) the must-fails and their pass neighbours, read by dsl-read alone (no lint)
  (for ([c core-controls])
    (match-define (list id text want) c)
    (define m (dsl-read text))
    (define vs (defn-verdicts m))
    (define v (or (assq 'f vs) (last vs)))          ; the defn under test is f, else the last one
    (define core-msg (with-handlers ([exn:fail:dsl-read? exn-message]) (dsl-core m) #f))
    (define ok (match want
                 ['covered (eq? (cadr v) 'covered)]
                 [(list 'rejected rx) (and (eq? (cadr v) 'rejected) (regexp-match? (pregexp rx) (caddr v)) core-msg #t)]
                 ['core-ok (not core-msg)]
                 [(list 'no-core rx) (and core-msg (regexp-match? (pregexp rx) core-msg) #t)]))
    (printf "CONTROL ~a ~a: ~a\n" id (if ok "ok" "FAILED") (or core-msg (format "~a" (cadr v))))
    (unless ok (bad! "control ~a: want ~a, got ~a ~a" id want (cadr v) (or core-msg ""))))
  (reverse problems))

;; ---------------------------------------------------------------- L0 (G2S-05)
;; specs/ledger.g2s.shen, machines ledger (v1) and ledger-v2, on the seed-42 corpora. Per machine:
;;   (a) golden   checks/oracle.rkt over the JSON spec writes oracle-input/-expected; their sha256
;;                must be the pins of checks/golden/ledger-v{1,2}.sha256 (the comparison target is
;;                the golden evidence, not a fresh oracle run)
;;   (b) dsl      k-step D-conc over dsl-read's typed core of the DSL machine (compiler/lang/
;;                l0-kstep.rkt) on oracle-input, byte-equal to oracle-expected (EL-1)
;;   (c) shen     sir-eval (lang/shen/sir-eval/machine.shen) over the Shen reader's S-IR of the same
;;                file, frames as decimal-string tokens, byte-equal to oracle-expected; run twice,
;;                the two output files identical (SM-0, SM-0F, SM-1, reverse M1)
;; One line per leg: "L0 <machine> <leg> equal|DIFFERENT|ERROR ...". A Shen leg that is not PASS
;; under G2S-R1 is UNKNOWN, which is red here.
(define l0-machines '((ledger "specs/ledger.json" "ledger-v1.sha256") (ledger-v2 "specs/ledger-v2.json" "ledger-v2.sha256")))
(define l0-source "specs/ledger.g2s.shen")
(define (file-sha p) (bytes->hex-string (sha256-bytes (file->bytes p))))
(define (golden-pins f)
  (for*/list ([l (file->lines (R "checks" "golden" f))] [m (in-value (regexp-match #px"^([0-9a-f]{64})  (\\S+)$" l))] #:when m)
    (cons (caddr m) (cadr m))))
;; "equal" or "DIFFERENT first-frame=N" (0-based line index)
(define (frames-cmp want got)
  (cond [(not (file-exists? got)) "ERROR no output"]
        [(equal? (file->bytes want) (file->bytes got)) "equal"]
        [else (define a (file->lines want)) (define b (file->lines got))
              (format "DIFFERENT first-frame=~a"
                      (or (for/first ([x a] [y b] [i (in-naturals)] #:unless (equal? x y)) i) (min (length a) (length b))))]))
(define (racket-run . args)
  (define o (open-output-string))
  (define ok (parameterize ([current-output-port o] [current-error-port o] [current-directory (root)])
               (apply system* (racket-exe) (map (lambda (a) (if (path? a) (path->string a) a)) args))))
  (values ok (get-output-string o)))
;; sir-eval (machine.shen) over the Shen reader's S-IR of SRC: one Shen run (through the bridge) for
;; every (machine . dir) of DIRS, reading dir/oracle-input and writing dir/OUT. (values verdict who output)
(define (sir-eval-leg gen src dirs out)
  (define props (build-path gen "g2s-sir-props.shen"))
  (call-with-output-file props #:exists 'truncate (lambda (o) (display (sir-props-text (read-table)) o)))
  (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) '("int64.shen" "printer.shen" "forms.shen" "sir.shen"))
                    (list "-l" (path->string (R "lang" "shen" "sir-eval" "machine.shen"))
                          "-l" (path->string props) "-e" "(g2s.sir-begin)" "-l" (path->string src))
                    (append* (for/list ([d dirs]) (list "-e" (format "(sir.l0-run ~a ~s ~s)" (car d) (path->string (build-path (cdr d) "oracle-input"))
                                                                     (path->string (build-path (cdr d) out)))))))
            #:timeout 1200))
(define (suite-l0 gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define src (R l0-source))
  (printf "L0 source ~a sha256=~a\n" l0-source (file-sha src))
  (for ([d (lint-file src)]) (bad! "~a lint: ~a" l0-source d))
  (define dirs
    (for/list ([m l0-machines])
      (match-define (list name json pins) m)
      (define dir (build-path gen (format "l0-~a" name)))
      (make-directory* dir)
      ;; (a)
      (define-values (ok out) (racket-run (R "checks" "oracle.rkt") (R json) dir))
      (define golden
        (if (not ok) (format "ERROR oracle.rkt: ~a" (tail-lines out 4))
            (let ([bad (for/list ([f '("oracle-input" "oracle-expected")]
                                  #:unless (equal? (assoc f (golden-pins pins)) (cons f (file-sha (build-path dir f)))))
                         f)])
              (if (null? bad) "equal" (format "DIFFERENT ~a" (string-join bad " "))))))
      (printf "L0 ~a golden ~a (~a vs checks/golden/~a)\n" name golden json pins)
      (unless (equal? golden "equal") (bad! "L0 ~a golden ~a" name golden))
      ;; (b)
      (define kout (build-path dir "dsl-kstep-out"))
      (define-values (kok kmsg) (if ok (racket-run (R "compiler" "lang" "l0-kstep.rkt") src (symbol->string name) (build-path dir "oracle-input") kout)
                                    (values #f "no corpus")))
      (define kv (if kok (frames-cmp (build-path dir "oracle-expected") kout) (format "ERROR ~a" (tail-lines kmsg 4))))
      (printf "L0 ~a dsl-kstep-vs-oracle ~a\n" name kv)
      (unless (equal? kv "equal") (bad! "L0 ~a dsl-kstep-vs-oracle ~a" name kv))
      (cons name dir)))
  ;; (c) both machines in one Shen run, twice
  (define legs (for/list ([k '(1 2)]) (call-with-values (lambda () (sir-eval-leg gen src dirs (format "shen-out-~a" k))) list)))
  (for ([d dirs])
    (define name (car d))
    (define-values (v1 v2) (values (car (car legs)) (car (cadr legs))))
    (define (out k) (build-path (cdr d) (format "shen-out-~a" k)))
    (define sv
      (cond [(not (and (eq? v1 'pass) (eq? v2 'pass)))
             (format "~a shen legs ~a/~a (G2S-R1)\n~a" (if (memq 'unknown (list v1 v2)) "UNKNOWN" "ERROR") v1 v2 (tail-lines (caddr (if (eq? v1 'pass) (cadr legs) (car legs))) 6))]
            [(not (equal? (file->bytes (out 1)) (file->bytes (out 2)))) "ERROR the two runs differ"]
            [else (frames-cmp (build-path (cdr d) "oracle-expected") (out 1))]))
    (printf "L0 ~a shen-vs-oracle ~a\n" name sv)
    (unless (equal? sv "equal") (bad! "L0 ~a shen-vs-oracle ~a" name sv)))
  (reverse problems))

;; ---------------------------------------------------------------- L1 (G2S-05b)
;; RATIFY.md "Orchestrator ruling: G2S-05's L1 leg (2026-12-15)", step A. The fixture typed-rp, spelt
;; twice: specs/typed-rp.g2s.shen (the DSL; sir-eval reads it) and checks/mutant-build.rkt shape-spec
;; typed-rp (the JSON G2-15 fixture; the K-IR leg runs it).
;;   identity  dsl-read's typed core of machine typed-rp against the JSON spelling: types, signature and
;;             transition rows equal?, and kir-verify's checked clauses (compiler.rkt checked-ledger)
;;             equal? -- typed, nothing erased (G2S-04c's condition 1). Non-vacuity: the DSL with one
;;             token edited (peek's 500 -> 501; reject-values cnt 3 -> 2) must come out DIFFERENT.
;;   K-IR      compiler/lang/l1-kstep.rkt (seed l1-seed, l1-frames frames plus its boundary frames):
;;             the typed frames for sir-eval, k-step D-conc on their words made by its own encoder
;;             (the codec's declaration index; never the elaborator's enc) decoded by the elaborator's
;;             dec (kir-out), and the control leg whose words the elaborator's enc made (kir-elab-out)
;;   Shen      sir-eval (machine.shen, sir.l1-run) over the Shen reader's S-IR of the DSL file on the
;;             typed frames, run twice (G2S-R1; the two outputs identical, no ERROR frame)
;; Lines: "L1 typed-rp identity ...", "L1 typed-rp shen-vs-kir equal|DIFFERENT ...",
;; "L1 typed-rp shen-vs-kir-elab-enc equal|DIFFERENT ...". SM-1 makes both comparisons DIFFERENT; EL-2
;; only the first (it moves the elaborator's codes, enc and dec together).
(define l1-source "specs/typed-rp.g2s.shen")
(define l1-seed 42)
(define l1-frames 2000)
(define (suite-l1 gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define src (R l1-source))
  (define dir (build-path gen "l1"))
  (make-directory* dir)
  (printf "L1 source ~a sha256=~a\n" l1-source (file-sha src))
  (for ([d (lint-file src)]) (bad! "~a lint: ~a" l1-source d))
  (define json (build-path dir "typed-rp.json"))
  (define-values (jok jmsg) (racket-run (R "checks" "mutant-build.rkt") "shape-spec" "typed-rp" json))
  (unless jok (bad! "L1 mutant-build shape-spec typed-rp: ~a" (tail-lines jmsg 4)))
  ;; identity
  (define compiler-fn (lambda (n) (dynamic-require (R "compiler" "compiler.rkt") n)))
  (define (core-of text) (cdr (or (assq 'typed-rp (sir-core-machines (dsl-core (dsl-read text)))) (error 'l1 "no machine typed-rp"))))
  (define (try thunk) (with-handlers ([exn:fail? (lambda (e) (list 'error (exn-message e)))]) (thunk)))
  (define (cmp a b) (if (equal? a b) "equal" "DIFFERENT"))
  (define (identity core j)
    (define checked-ledger (compiler-fn 'checked-ledger))
    (list (cmp (hash-ref core 'types #f) (hash-ref j 'types))
          (cmp (hash-ref core 'signature #f) (hash-ref j 'signature))
          (cmp (hash-ref core 'transitions #f) (hash-ref j 'transitions))
          (cmp (try (lambda () (checked-ledger core))) (try (lambda () (checked-ledger j))))))
  (define text (file->bytes src))
  (when jok
    (define j (call-with-input-file json read-json))
    (define id (try (lambda () (identity (core-of text) j))))
    (define line (if (eq? (car id) 'error) (format "ERROR ~a" (cadr id))
                     (apply format "types=~a sig=~a transitions=~a clauses=~a" id)))
    (printf "L1 typed-rp identity ~a\n" line)
    (unless (equal? id '("equal" "equal" "equal" "equal")) (bad! "L1 typed-rp identity ~a" line))
    (for ([c '(("peek-hold-501" "(le (get-or (field (get slots idx) hold) 0) 500)" "(le (get-or (field (get slots idx) hold) 0) 501)")
               ("reject-cnt-2" "(reject-values (cnt 3))" "(reject-values (cnt 2))"))])
      (match-define (list cid from to) c)
      (define t2 (string->bytes/utf-8 (string-replace (bytes->string/utf-8 text) from to #:all? #f)))
      (define v (cond [(equal? t2 text) (list "ERROR" "the edit did not apply")]
                      [else (try (lambda () (identity (core-of t2) j)))]))
      (define ok (and (not (eq? (car v) 'error)) (member "DIFFERENT" v) #t))
      (printf "L1 control identity ~a: ~a ~a\n" cid (if ok "DIFFERENT, as required" "NOT CAUGHT") v)
      (unless ok (bad! "L1 control identity ~a not caught: ~a" cid v))))
  ;; the K-IR leg
  (define-values (kok kmsg) (if jok (racket-run (R "compiler" "lang" "l1-kstep.rkt") json dir (number->string l1-seed) (number->string l1-frames))
                                (values #f "no JSON spelling")))
  (printf "~a\n" (if kok (string-trim kmsg) (format "L1 typed-rp K-IR leg ERROR ~a" (tail-lines kmsg 4))))
  (unless kok (bad! "L1 typed-rp K-IR leg failed"))
  ;; the Shen leg, twice
  (define props (build-path gen "g2s-sir-props.shen"))
  (call-with-output-file props #:exists 'truncate (lambda (o) (display (sir-props-text (read-table)) o)))
  (define (shen-leg k)
    (call-with-values
     (lambda ()
       (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) '("int64.shen" "printer.shen" "forms.shen" "sir.shen"))
                         (list "-l" (path->string (R "lang" "shen" "sir-eval" "machine.shen"))
                               "-l" (path->string props) "-e" "(g2s.sir-begin)" "-l" (path->string src)
                               "-e" (format "(sir.l1-run typed-rp ~s ~s)" (path->string (build-path dir "l1-input"))
                                            (path->string (build-path dir (format "shen-out-~a" k))))))
                 #:timeout 1200))
     list))
  (define legs (if kok (list (shen-leg 1) (shen-leg 2)) '()))
  (when kok
    (define-values (v1 v2) (values (car (car legs)) (car (cadr legs))))
    (define out1 (build-path dir "shen-out-1"))
    (define errors (if (file-exists? out1) (for/sum ([l (file->lines out1)]) (if (regexp-match? #rx"^ERROR" l) 1 0)) 0))
    (define shen-state
      (cond [(not (and (eq? v1 'pass) (eq? v2 'pass)))
             (format "~a shen legs ~a/~a (G2S-R1)\n~a" (if (memq 'unknown (list v1 v2)) "UNKNOWN" "ERROR") v1 v2
                     (tail-lines (caddr (if (eq? v1 'pass) (cadr legs) (car legs))) 6))]
            [(not (equal? (file->bytes out1) (file->bytes (build-path dir "shen-out-2")))) "ERROR the two runs differ"]
            [(> errors 0) (format "ERROR ~a frames raised in sir-eval" errors)]
            [else #f]))
    (for ([leg '(("shen-vs-kir" "kir-out") ("shen-vs-kir-elab-enc" "kir-elab-out"))])
      (define v (or shen-state (frames-cmp (build-path dir (cadr leg)) out1)))
      (printf "L1 typed-rp ~a ~a\n" (car leg) v)
      (unless (equal? v "equal") (bad! "L1 typed-rp ~a ~a" (car leg) v))))
  (reverse problems))

;; ---------------------------------------------------------------- L2 and DX (G2S-06′a)
;; L2 (INTEGRATION §6.2; G2-DAG-PG row G2S-06′a): sir-eval's queries and DML
;; (lang/shen/sir-eval/q.shen) against q-interp under Q-conc on the q-oracle DB and the NULL
;; (checks/qnull), contains / collation (checks/qcoll), strict (checks/qstrict), lock (checks/qlock)
;; and transaction (checks/qtx) corpora, plus the L2 supplement lang/shen/kx/l2/ (keyless max/min,
;; NOT over a NULL contains / Kleene or, a plain left-join; the qtx update cases with a literal touch;
;; corpus c7: specs/c7-shaped.g2s.shen's own queries against hand-written Q-IR twins). G2S-06′b adds
;; the pagination corpora (checks/qpage: order, the first page and keyset over int, enum and collated
;; keys, NULL first or last) and the aggregate corpus (checks/qagg: keyed groups, count, count-col,
;; sum, min, max, HAVING). An order-sensitive case prints "ORD <position> <row>" on both sides, so
;; the sorted comparison still sees the order.
;; compiler/lang/l2-diff.rkt (untrusted) translates every Q-IR case with a DSL spelling into a DSL
;; module, writes the data and q-interp's expectation; sir-eval runs over the Shen reader's S-IR of
;; that module, twice in one process each (G2S-R1), and the two outputs must be byte-identical. Per
;; corpus, every case's facts must equal q-interp's (bags: rows sorted; HELD items sorted). The cases
;; without a DSL spelling are listed and must equal lang/shen/kx/l2/skips.rktd exactly. Lines:
;; "L2 <corpus> source sha256=... cases=N skipped=K", "L2 <corpus> shen-vs-q-interp equal|DIFFERENT ...",
;; and sir-eval's "L2 cases=N inferences=I" per corpus.
(define l2-corpora '("qoracle" "qnull" "qcoll" "l2supp" "qpage" "qpagepg" "qagg" "c7" "qstrict" "l2strict" "qlock" "qtx" "l2tx"))
(define (l2-facts path)
  (define h (make-hash))
  (for ([l (file->lines path)])
    (match (regexp-match #px"^([0-9]+) (.*)$" l)
      [(list _ i r)
       (define r* (match (regexp-match #px"^(T[0-9]+ HELD [0-9]+) ?(.*)$" r)
                    [(list _ h items) (string-append h " " (string-join (sort (string-split items ",") string<?) ","))]
                    [#f r]))
       (hash-update! h (string->number i) (lambda (xs) (cons r* xs)) '())]
      [_ (hash-update! h 'bad (lambda (xs) (cons l xs)) '())]))
  (for/hash ([(k v) (in-hash h)]) (values k (sort v string<?))))
(define (l2-shen-leg gen dir out)
  (define props (build-path gen "g2s-sir-props.shen"))
  (call-with-output-file props #:exists 'truncate (lambda (o) (display (sir-props-text (read-table)) o)))
  (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) '("int64.shen" "printer.shen" "forms.shen" "sir.shen"))
                    (list "-l" (path->string (R "lang" "shen" "sir-eval" "machine.shen"))
                          "-l" (path->string (R "lang" "shen" "sir-eval" "q.shen")) "-l" (path->string props))
                    (append* (for/list ([c l2-corpora])
                               (list "-e" "(g2s.sir-begin)" "-l" (path->string (build-path dir (format "~a.g2s.shen" c)))
                                     "-l" (path->string (build-path dir (format "~a.data.shen" c)))
                                     "-e" (format "(q.l2-run ~s)" (path->string (build-path dir (format "~a.~a" c out))))))))
            #:timeout 1200))
(define (suite-l2 gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define dir (build-path gen "l2"))
  (define-values (ok out) (racket-run (R "compiler" "lang" "l2-diff.rkt") "prep" dir))
  (cond
    [(not ok) (bad! "l2-diff prep failed: ~a" (tail-lines out 8))]
    [else
     (define skips (for/list ([m (regexp-match* #px"(?m:^L2-SKIP (\\S+) (\\S+) (.*)$)" out #:match-select cdr)]) m))
     (for ([s skips]) (printf "L2-SKIP ~a ~a ~a\n" (car s) (cadr s) (caddr s)))
     (define pinned (call-with-input-file (R "lang" "shen" "kx" "l2" "skips.rktd") read))
     (define got (sort (for/list ([s skips]) (list (car s) (cadr s))) string<? #:key (lambda (x) (string-join x " "))))
     (define want (sort (for/list ([p pinned]) (list (symbol->string (car p)) (symbol->string (cadr p)))) string<? #:key (lambda (x) (string-join x " "))))
     (unless (equal? got want)
       (bad! "L2 skip set differs from lang/shen/kx/l2/skips.rktd: new ~a, gone ~a" (remove* want got) (remove* got want)))
     (define legs (for/list ([k '(1 2)]) (call-with-values (lambda () (l2-shen-leg gen dir (format "out~a" k))) list)))
     (define v1 (car (car legs))) (define v2 (car (cadr legs)))
     (for ([l (regexp-match* #px"(?m:^L2 cases=[0-9]+ inferences=[0-9]+ secs=\\S+$)" (caddr (car legs)))] [c l2-corpora])
       (printf "L2 ~a sir-eval ~a\n" c (substring l 3)))
     (for ([c l2-corpora])
       (define (f ext) (build-path dir (format "~a.~a" c ext)))
       (define names (file->lines (f "names")))
       (printf "L2 ~a source sha256=~a data sha256=~a cases=~a skipped=~a\n" c (file-sha (f "g2s.shen")) (file-sha (f "data.shen"))
               (length names) (count (lambda (s) (equal? (car s) c)) skips))
       (when (null? names) (bad! "L2 ~a: no case with a DSL spelling" c))
       (define verdict
         (cond
           [(not (and (eq? v1 'pass) (eq? v2 'pass)))
            (format "~a shen legs ~a/~a (G2S-R1)\n~a" (if (memq 'unknown (list v1 v2)) "UNKNOWN" "ERROR") v1 v2
                    (tail-lines (caddr (if (eq? v1 'pass) (cadr legs) (car legs))) 6))]
           [(not (and (file-exists? (f "out1")) (file-exists? (f "out2")))) "ERROR no output"]
           [(not (equal? (file->bytes (f "out1")) (file->bytes (f "out2")))) "ERROR the two runs differ"]
           [else
            (define e (l2-facts (f "expected")))
            (define g (l2-facts (f "out1")))
            (define diff (for/list ([i (in-range (length names))] #:unless (equal? (hash-ref e i #f) (hash-ref g i #f))) i))
            (cond [(hash-ref g 'bad #f) (format "ERROR unframed output ~s" (hash-ref g 'bad))]
                  [(null? diff) (format "equal cases=~a" (length names))]
                  [else (define i (car diff))
                        (format "DIFFERENT ~a of ~a cases, first case=~a ~a\n  q-interp ~s\n  sir-eval ~s" (length diff) (length names) i
                                (list-ref names i) (hash-ref e i #f) (hash-ref g i #f))])]))
       (printf "L2 ~a shen-vs-q-interp ~a\n" c verdict)
       (unless (regexp-match? #rx"^equal" verdict) (bad! "L2 ~a shen-vs-q-interp ~a" c (car (string-split verdict "\n")))))])
  (reverse problems))

;; L3 (G2S-07): sir-eval's ops (lang/shen/sir-eval/op.shen) against compiler/lang/l3-loop.rkt, the
;; test-only stepping loop (q-interp answers Query/Dml, the script answers ports, locks and the
;; pipeline; its Req trace is checked to be a path of op-elab's op machine, "L3-MACHINE ok"). Variants:
;; as-is (specs/c7-shaped.g2s.shen: every flag valuation x dry x lock answer, the pipeline, port and
;; validation outcomes, and the replayable fg-f4 traces) and dev-4224 (the same cases under the
;; deviation, whose kick is a post-commit emit). Per variant: two Shen runs byte-identical, equal to the
;; loop case by case; on every dry request issue-events receives nothing; the trace skip set equals
;; lang/shen/kx/l3/skips.rktd; every replayed trace gives its recorded status and written tables.
(define l3-variants '("as-is" "dev-4224" "dev-4228-fix" "as-is+name-index"))
(define (l3-shen-leg gen dir out)
  (define props (build-path gen "g2s-sir-props.shen"))
  (call-with-output-file props #:exists 'truncate (lambda (o) (display (sir-props-text (read-table)) o)))
  (run-shen (append (append-map (lambda (f) (list "-l" (path->string (kernel-path f)))) '("int64.shen" "printer.shen" "forms.shen" "sir.shen"))
                    (list "-l" (path->string (R "lang" "shen" "sir-eval" "machine.shen"))
                          "-l" (path->string (R "lang" "shen" "sir-eval" "q.shen"))
                          "-l" (path->string (R "lang" "shen" "sir-eval" "op.shen"))
                          "-l" (path->string (R "lang" "shen" "sir-eval" "inv.shen")) "-l" (path->string props)
                          "-e" "(g2s.sir-begin)" "-l" (path->string (build-path dir "l3.g2s.shen"))
                          "-l" (path->string (build-path dir "l3.data.shen"))
                          "-e" (format "(op.l3-run ~s)" (path->string (build-path dir out)))))
            #:timeout 1200))
(define (suite-l3 gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (for ([variant l3-variants])
    (define dir (build-path gen "l3" variant))
    (define-values (ok out) (racket-run (R "compiler" "lang" "l3-loop.rkt") "prep" dir variant))
    (for ([l (regexp-match* #px"(?m:^L3-(?:CORPUS|TRACES|MACHINE|CHECK|PROTOCOL) .*$)" out)]) (printf "~a\n" l))
    (unless (regexp-match? (pregexp (string-append "(?m:^L3-CHECK " (regexp-quote variant) " pass$)")) out)
      (bad! "l3 ~a: op-elab rejects the module (see L3-CHECK)" variant))
    (cond
      [(not ok) (bad! "l3-loop prep ~a failed: ~a" variant (tail-lines out 8))]
      [(not (regexp-match? #px"(?m:^L3-MACHINE ok=[0-9]+$)" out)) (bad! "l3-loop ~a: no L3-MACHINE ok line" variant)]
      [else
       (when (equal? variant "as-is")
         (define skips (regexp-match* #px"(?m:^L3-SKIP (\\S+) (.*)$)" out #:match-select cdr))
         (for ([sk skips]) (printf "L3-SKIP ~a ~a\n" (car sk) (cadr sk)))
         (define pinned (call-with-input-file (R "lang" "shen" "kx" "l3" "skips.rktd") read))
         (unless (equal? (sort (map (lambda (x) (string-join x " ")) skips) string<?)
                         (sort (map (lambda (p) (string-append (symbol->string (car p)) " " (cadr p))) pinned) string<?))
           (bad! "L3 trace skip set differs from lang/shen/kx/l3/skips.rktd: new ~a, gone ~a"
                 (remove* (map (lambda (p) (list (symbol->string (car p)) (cadr p))) pinned) skips)
                 (remove* skips (map (lambda (p) (list (symbol->string (car p)) (cadr p))) pinned))))
         (define traces (regexp-match* #px"(?m:^L3-TRACE (\\S+) status=(\\S+) tables=(\\S*) replayed-status=(\\S+) replayed-tables=(\\S*)$)" out #:match-select cdr))
         (when (null? traces) (bad! "L3: no trace replayed"))
         (for ([t traces])
           (unless (and (equal? (list-ref t 1) (list-ref t 3)) (equal? (list-ref t 2) (list-ref t 4)))
             (bad! "L3 trace ~a: recorded status ~a tables ~s, replayed ~a ~s" (car t) (list-ref t 1) (list-ref t 2) (list-ref t 3) (list-ref t 4))))
         (printf "L3 traces replayed=~a equal=~a\n" (length traces)
                 (count (lambda (t) (and (equal? (list-ref t 1) (list-ref t 3)) (equal? (list-ref t 2) (list-ref t 4)))) traces)))
       (define (f x) (build-path dir x))
       (define-values (names verdict) (l3-compare gen dir variant))
       (printf "L3 ~a shen-vs-loop ~a\n" variant verdict)
       (unless (regexp-match? #rx"^equal" verdict) (bad! "L3 ~a shen-vs-loop ~a" variant (car (string-split verdict "\n"))))
       (define x3 (for/sum ([l (file->lines (f "l3.expected"))]) (if (regexp-match? #px"^[0-9]+ X3 " l) 1 0)))
       (printf "L3 ~a X3 lines=~a\n" variant x3)
       (when (and (member variant '("as-is" "dev-4228-fix" "as-is+name-index")) (zero? x3)) (bad! "L3 ~a: no X3 line (the claim differential would be vacuous)" variant))
       ;; a claim reading that failed on either side is no comparison (G2S-08′ review)
       (define (x3-errors p) (if (file-exists? p) (for/sum ([l (file->lines p)]) (if (regexp-match? #px"X3 \\S+ ERROR" l) 1 0)) 0))
       (define x3e (+ (x3-errors (f "l3.expected")) (x3-errors (f "out1"))))
       (printf "L3 ~a X3 ERROR lines=~a\n" variant x3e)
       (unless (zero? x3e) (bad! "L3 ~a: ~a X3 ERROR lines (a claim reading failed)" variant x3e))
       ;; under dry-run issue-events receives nothing (the G2S-07 row), on both sides
       (define dry-cases (for/list ([n names] [i (in-naturals)] #:when (equal? (cadr n) "1")) i))
       (define (emits path) (for/sum ([l (file->lines path)]) (match (regexp-match #px"^([0-9]+) REQ emit issue-events " l)
                                                              [(list _ i) (if (memv (string->number i) dry-cases) 1 0)] [#f 0])))
       (define dry-emits (+ (emits (f "l3.expected")) (if (file-exists? (f "out1")) (emits (f "out1")) 0)))
       (define live-emits (for/sum ([l (file->lines (f "l3.expected"))]) (if (regexp-match? #px"^[0-9]+ REQ emit issue-events " l) 1 0)))
       (printf "L3 ~a dry-run cases=~a issue-events requests=~a (all cases: ~a)\n" variant (length dry-cases) dry-emits live-emits)
       (when (zero? live-emits) (bad! "L3 ~a: no case requests issue-events (the dry-run check would be vacuous)" variant))
       (when (null? dry-cases) (bad! "L3 ~a: no dry-run case" variant))
       (unless (zero? dry-emits) (bad! "L3 ~a: issue-events receives ~a requests under dry-run" variant dry-emits))]))
  ;; X3 is no comparison of a claim whose assume never holds (G2S-DESIGN §2.7: a status needs X3): every
  ;; invariant X1 gives PASS-bounded or EXPECTED-FAIL (lang/shen/kx/inv/expected.rktd) has an A=T line
  ;; in some variant (n4 and n5 assume has-issue-name-unique: the as-is+name-index pass)
  (define decided
    (remove-duplicates (for/list ([r (call-with-input-file (R "lang" "shen" "kx" "inv" "expected.rktd") read)]
                                  #:when (member (list-ref r 4) '("PASS-bounded" "EXPECTED-FAIL")))
                         (car r))))
  (for ([id decided])
    (define n (for*/sum ([v l3-variants]
                         [p (in-value (build-path gen "l3" v "l3.expected"))] #:when (file-exists? p)
                         [l (file->lines p)])
                (if (regexp-match? (pregexp (string-append "^[0-9]+ X3 " (regexp-quote id) " A=T")) l) 1 0)))
    (printf "L3 X3 ~a A=T lines=~a\n" id n)
    (when (zero? n) (bad! "L3 X3 ~a: no case where its assume holds (its X3 leg is vacuous)" id)))
  (reverse problems))
;; one prepared L3 dir: two Shen runs, byte-identical, compared case by case with l3.expected
;; -> (values names verdict)
(define (l3-compare gen dir variant)
       (define (f x) (build-path dir x))
       (define names (for/list ([l (file->lines (f "l3.names"))]) (string-split l " ")))
       (define legs (for/list ([k '(1 2)]) (call-with-values (lambda () (l3-shen-leg gen dir (format "out~a" k))) list)))
       (define v1 (car (car legs))) (define v2 (car (cadr legs)))
       (for ([l (regexp-match* #px"(?m:^L3 cases=[0-9]+ inferences=[0-9]+$)" (caddr (car legs)))])
         (printf "L3 ~a sir-eval ~a\n" variant (substring l 3)))
       (printf "L3 ~a source sha256=~a data sha256=~a cases=~a\n" variant (file-sha (f "l3.g2s.shen")) (file-sha (f "l3.data.shen")) (length names))
       (define verdict
         (cond
           [(not (and (eq? v1 'pass) (eq? v2 'pass)))
            (format "~a shen legs ~a/~a (G2S-R1)\n~a" (if (memq 'unknown (list v1 v2)) "UNKNOWN" "ERROR") v1 v2
                    (tail-lines (caddr (if (eq? v1 'pass) (cadr legs) (car legs))) 6))]
           [(not (and (file-exists? (f "out1")) (file-exists? (f "out2")))) "ERROR no output"]
           [(not (equal? (file->bytes (f "out1")) (file->bytes (f "out2")))) "ERROR the two runs differ"]
           [else
            (define e (l2-facts (f "l3.expected")))
            (define g (l2-facts (f "out1")))
            (define diff (for/list ([i (in-range (length names))] #:unless (equal? (hash-ref e i #f) (hash-ref g i #f))) i))
            (cond [(hash-ref g 'bad #f) (format "ERROR unframed output ~s" (hash-ref g 'bad))]
                  [(null? diff) (format "equal cases=~a" (length names))]
                  [else (define i (car diff))
                        (define el (reverse (hash-ref e i '()))) (define gl (reverse (hash-ref g i '())))
                        (define k (or (for/first ([a el] [b gl] [j (in-naturals)] #:unless (equal? a b)) j) (min (length el) (length gl))))
                        (format "DIFFERENT ~a of ~a cases, first case=~a ~a line ~a\n  loop     ~s\n  sir-eval ~s" (length diff) (length names) i
                                (car (list-ref names i)) k (and (< k (length el)) (list-ref el k)) (and (< k (length gl)) (list-ref gl k)))])]))
       (values names verdict))

;; G2S-08′ (G2S-DAG row G2S-08, G2-DAG-PG row G2S-08′; G2S-DESIGN §2.7, §4.1, §4.2, §4.4): the invariants
;; of specs/c7-shaped.g2s.shen through compiler/lang/inv-x1.rkt (checked).
;;   X2   every query's Q-IR elaborated from dsl-read's S-IR equals its L2-validated twin
;;        (lang/shen/kx/l2/c7-queries.json; L2 compares the twins with sir-eval); INV-M1 is red here
;;   X1   the verdict table equals lang/shen/kx/inv/expected.rktd; every entry's source sha256 is
;;        specs/c7-shaped.g2s.shen's and its provenance dsl-read; n3's cited set equals its relies;
;;        every witness of n3 is sat; inv-x1 exits 0 (no RED: no vacuous antecedent, no unwitnessed
;;        counterexample of an expected witness set)
;;   controls  INV-M3 (a spec-source mutant: draft-visible in q-max-pseq-visible only -> (> i.status 0))
;;        and INV-M4 (the lh-nonactive witness deleted): n3 FAIL; INV-M5′ (no lr-11 audit and no
;;        generated constraint): every n3 entry UNKNOWN, none EXPECTED-FAIL; NONDSL-1 (the queries' IR
;;        from the hand-written twins): RED, exit 1
;;   replay  every witness model, as an L3 case with its own seeded database (l3-loop replay), run by
;;        the loop and twice by sir-eval: equal, and each case's X3 line shows P=T C=F and its own
;;        witness T (§4.4 item 3)
;; X1-OP (G2S-08′ review): l3-loop x1-op runs every L3 case of a variant through inv-x1's x1-op-check
;; (run-op with every draw pinned to the case, the pre database its seed) and compares the outcome
;; with the loop's (status, error tag, post rows, counters, DML statements reached, ports emitted).
;; Every case equal, the case count the corpus's; with the name index (has-issue-name-unique set, the
;; loop applying UNIQUE issue(project_id, name) under the collation key) some insert must hit it.
(define (suite-x1op gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (for ([run '(("as-is") ("dev-4224") ("dev-4228-fix") ("as-is" "--name-index") ("dev-4228-fix" "--name-index"))])
    (define-values (ok out) (apply racket-run (R "compiler" "lang" "l3-loop.rkt") "x1-op" run))
    (define diffs (regexp-match* #px"(?m:^X1-OP \\S+ [0-9]+ \\S+ DIFFERENT.*$)" out))
    (for ([d (take diffs (min 5 (length diffs)))]) (printf "~a\n" d))
    (define corpus (regexp-match #px"(?m:^X1-OP-CORPUS variant=(\\S+) cases=([0-9]+) equal=([0-9]+)(?: index-dup-key=([0-9]+))?$)" out))
    (cond
      [(not ok) (bad! "x1-op ~a failed: ~a" run (tail-lines out 6))]
      [(not corpus) (bad! "x1-op ~a: no X1-OP-CORPUS line" run)]
      [else
       (printf "~a\n" (car corpus))
       (define lines (length (regexp-match* #px"(?m:^X1-OP \\S+ [0-9]+ \\S+ equal$)" out)))
       (unless (and (> (string->number (caddr corpus)) 0) (equal? (caddr corpus) (cadddr corpus)) (= lines (string->number (caddr corpus))))
         (bad! "X1-OP ~a DIFFERENT: ~a of ~a cases equal" (cadr corpus) (cadddr corpus) (caddr corpus)))
       (when (and (member "--name-index" run) (equal? (car run) "as-is") (not (and (list-ref corpus 4) (> (string->number (list-ref corpus 4)) 0))))
         (bad! "X1-OP ~a: no insert hits the name index (the tenant-param unique leg would be vacuous)" (cadr corpus)))]))
  (reverse problems))

(define (suite-inv gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define src (R "specs" "c7-shaped.g2s.shen"))
  (define pinned (file-sha src))
  (define inv (R "compiler" "lang" "inv-x1.rkt"))
  ;; X2
  (define-values (ok2 o2) (racket-run inv "x2" src (R "lang" "shen" "kx" "l2" "c7-queries.json")))
  (display o2)
  (define x2 (regexp-match* #px"(?m:^X2 (\\S+) (equal|DIFFERENT)$)" o2 #:match-select cdr))
  (when (null? x2) (bad! "X2: no query compared"))
  (for ([x x2] #:unless (equal? (cadr x) "equal")) (bad! "X2 ~a DIFFERENT" (car x)))
  (unless ok2 (bad! "X2: inv-x1 x2 failed"))
  ;; X1
  (define (x1 out . opts)
    (apply racket-run inv "run" src (build-path gen out) "-M" "3" opts))
  (define (tenants) (list "--audit" "tenant-clean" (path->string (R "lang" "shen" "kx" "inv" "tenant-clean"))
                          "--audit" "tenant-dirty" (path->string (R "lang" "shen" "kx" "inv" "tenant-dirty"))))
  (define (entries o) (regexp-match* #px"(?m:^INV (\\S+) (\\S+) (\\S+) (\\S+) level=(\\S+) cited=(\\S*) witnesses=(\\S*) source=(\\S+)$)" o #:match-select cdr))
  (define-values (ok1 o1) (apply x1 "inv.json" (tenants)))
  (display o1)
  (unless ok1 (bad! "X1: inv-x1 run failed: ~a" (tail-lines o1 4)))
  (define es (entries o1))
  (define want (call-with-input-file (R "lang" "shen" "kx" "inv" "expected.rktd") read))
  (define got (for/list ([e es]) (list (list-ref e 0) (list-ref e 1) (list-ref e 2) (list-ref e 3) (list-ref e 4) (list-ref e 5))))
  (unless (equal? got want)
    (bad! "X1 verdict table differs from lang/shen/kx/inv/expected.rktd: extra ~s missing ~s" (remove* want got) (remove* got want)))
  (for ([e es] #:unless (equal? (list-ref e 7) pinned)) (bad! "X1 ~a: source sha256 ~a is not specs/c7-shaped.g2s.shen's ~a" (car e) (list-ref e 7) pinned))
  (printf "X1 entries=~a source sha256=~a (specs/c7-shaped.g2s.shen)\n" (length es) pinned)
  ;; n3: cited = relies, every witness sat
  (define relies (for/first ([f (sir-module-forms (dsl-read (file->bytes src)))] #:when (and (pair? f) (eq? (car f) 'invariant) (eq? (cadr f) 'n3-proj-seq-unique-naive)))
                   (string-join (for/list ([x (cdr (or (assq 'relies (cddr f)) '(relies)))]) (string-upcase (symbol->string x))) ",")))
  (for ([e es] #:when (equal? (car e) "n3-proj-seq-unique-naive"))
    (unless (equal? (list-ref e 5) relies) (bad! "n3 ~a ~a: cited ~a, relies ~a" (list-ref e 2) (list-ref e 3) (list-ref e 5) relies))
    (unless (equal? (sort (string-split (list-ref e 6) ",") string<?) '("d-g03:sat" "lh-nonactive:sat" "sdlcd-4228:sat"))
      (bad! "n3 ~a ~a: witnesses ~a" (list-ref e 2) (list-ref e 3) (list-ref e 6))))
  (printf "X1 n3 relies=~a\n" relies)
  ;; controls on scratch sources
  (define text (file->string src))
  (define (scratch name f)
    (define p (build-path gen name))
    (call-with-output-file p #:exists 'truncate (lambda (o) (write-string (f text) o)))
    p)
  (define (only-n3 p out . opts)
    (define-values (ok o) (apply racket-run inv "run" p (build-path gen out) "-M" "3" "--only" "n3-proj-seq-unique-naive" opts))
    (values ok o (entries o)))
  ;; text edits by position: the first S after the first A (and before the next B when given)
  (define (edit t a s r [b #f])
    (define ia (let ([m (regexp-match-positions (regexp-quote a) t)]) (and m (caar m))))
    (define is (and ia (let ([m (regexp-match-positions (regexp-quote s) t ia)]) (and m (caar m)))))
    (define ib (and is b (let ([m (regexp-match-positions (regexp-quote b) t (add1 ia))]) (and m (caar m)))))
    (cond [(or (not is) (and ib (> is ib))) (bad! "control edit: ~s not found after ~s" s a) t]
          [else (string-append (substring t 0 is) r (substring t (+ is (string-length s))))]))
  (define (cut t a b)
    (define ia (let ([m (regexp-match-positions (regexp-quote a) t)]) (and m (caar m))))
    (define ib (and ia (let ([m (regexp-match-positions (regexp-quote b) t ia)]) (and m (caar m)))))
    (if (and ia ib) (string-append (substring t 0 ia) (substring t ib)) (begin (bad! "control cut: ~s .. ~s not found" a b) t)))
  (define-values (okm3 om3 em3)
    (only-n3 (scratch "inv-m3.g2s.shen" (lambda (t) (edit t "(query q-max-pseq-visible " "(draft-visible i actor show)" "(> i.status 0)" "(query ")))
             "inv-m3.json"))
  (printf "CONTROL INV-M3 ~a\n" (map (lambda (e) (list-ref e 4)) em3))
  (unless (and (pair? em3) (andmap (lambda (e) (equal? (list-ref e 4) "FAIL")) em3)) (bad! "INV-M3: n3 is not FAIL (~a)" (map (lambda (e) (list-ref e 4)) em3)))
  (define-values (okm4 om4 em4)
    (only-n3 (scratch "inv-m4.g2s.shen" (lambda (t) (cut t "    (witness lh-nonactive " "    (witness d-g03 ")))
             "inv-m4.json"))
  (printf "CONTROL INV-M4 ~a\n" (map (lambda (e) (list-ref e 4)) em4))
  (unless (and (pair? em4) (andmap (lambda (e) (equal? (list-ref e 4) "FAIL")) em4)) (bad! "INV-M4: n3 is not FAIL (~a)" (map (lambda (e) (list-ref e 4)) em4)))
  ;; INV-M5′: the clean tenant's dump with lr-11's audit binding dropped, and no generated constraint:
  ;; every n3 entry (that tenant's as-is, the no-audit as-is, the target) UNKNOWN, never EXPECTED-FAIL
  (define-values (okm5 om5 em5) (only-n3 src "inv-m5.json" "--no-constraints" "--audit" "tenant-clean"
                                         (path->string (R "lang" "shen" "kx" "inv" "tenant-clean")) "--drop-audit" "LR-11"))
  (printf "CONTROL INV-M5' ~a\n" (map (lambda (e) (list (list-ref e 2) (list-ref e 3) (list-ref e 4))) em5))
  (unless (and (pair? em5) (andmap (lambda (e) (equal? (list-ref e 4) "UNKNOWN")) em5)
               (for/or ([e em5]) (and (equal? (list-ref e 2) "as-is") (equal? (list-ref e 3) "tenant-clean")))
               (for/or ([e em5]) (equal? (list-ref e 2) "target")))
    (bad! "INV-M5': an n3 entry is not UNKNOWN, or the tenant-clean / target entry is missing (~a)" em5))
  (define-values (okn on) (racket-run inv "run" src (build-path gen "nondsl.json") "-M" "3" "--only" "n1-fresh-visible" "--queries-from" (path->string (R "lang" "shen" "kx" "l2" "c7-queries.json"))))
  (printf "CONTROL NONDSL-1 ~a\n" (if (and (not okn) (regexp-match? #px"(?m:^RED n1-fresh-visible: .*provenance fixture:)" on)) "RED" "not red"))
  (unless (and (not okn) (regexp-match? #px"(?m:^RED n1-fresh-visible: .*provenance fixture:)" on)) (bad! "NONDSL-1: an obligation whose IR came from the fixture is not red"))
  ;; NONDSL-1 by data (G2S-08′ review): a fixture whose Q-IR is not dsl-read's (q-max-pseq-visible's
  ;; aggregate over seq_num instead of proj_seq_num) is red on the IR hash, before any label is read
  (define foreign (build-path gen "nondsl-foreign.json"))
  (let* ([j (call-with-input-file (R "lang" "shen" "kx" "l2" "c7-queries.json") read-json)]
         [qs (hash-ref j 'queries)])
    (call-with-output-file foreign #:exists 'truncate
      (lambda (o) (write-json (hash-set j 'queries (for/list ([q qs]) (if (equal? (hash-ref q 'name) "q-max-pseq-visible") (hash-set q 'spec (list-set (hash-ref q 'spec) 3 '(("m" ("max" "seq_num"))))) q))) o))))
  (define-values (okf of) (racket-run inv "run" src (build-path gen "nondsl-f.json") "-M" "3" "--only" "n1-fresh-visible" "--queries-from" (path->string foreign)))
  (define foreign-red (and (not okf) (regexp-match? #px"(?m:^RED n1-fresh-visible: .*IR sha256 )" of)))
  (printf "CONTROL NONDSL-1-IR ~a\n" (if foreign-red "RED" "not red"))
  (unless foreign-red (bad! "NONDSL-1-IR: an obligation over a foreign Q-IR is not red on the IR hash"))
  ;; replay
  (define rdir (build-path gen "inv-replay"))
  (define-values (okr orr) (racket-run (R "compiler" "lang" "l3-loop.rkt") "replay" rdir (path->string (build-path gen "inv.json"))))
  (display orr)
  (define rcases (regexp-match* #px"(?m:^REPLAY-CASE (\\S+)$)" orr #:match-select cadr))
  (cond
    [(not okr) (bad! "replay prep failed: ~a" (tail-lines orr 6))]
    [(not (= (length rcases) 3)) (bad! "replay: ~a cases, want n3's three witnesses" (length rcases))]
    [else
     (define-values (names verdict) (l3-compare gen rdir "replay"))
     (printf "REPLAY shen-vs-loop ~a\n" verdict)
     (unless (regexp-match? #rx"^equal" verdict) (bad! "replay shen-vs-loop ~a" (car (string-split verdict "\n"))))
     (define lines (file->lines (build-path rdir "l3.expected")))
     (for ([c rcases] [i (in-naturals)])
       (define hole (cadr (regexp-match #px"^replay-n3-proj-seq-unique-naive-(.*)$" c)))
       (define l (for/first ([x lines] #:when (regexp-match? (pregexp (format "^~a X3 n3-proj-seq-unique-naive " i)) x)) x))
       (define ok (and l (regexp-match? #px" A=T P=T C=F " l) (regexp-match? (pregexp (format " W:~a=T" (regexp-quote hole))) l)))
       (printf "REPLAY ~a ~a\n" c (if ok "reproduces the counterexample and its witness" (format "DOES NOT reproduce: ~a" l)))
       (unless ok (bad! "replay ~a does not reproduce its counterexample" c)))])
  (reverse problems))

;; DX (G2S-DESIGN §2.5): every defn of specs/c7-shaped.g2s.shen and of the KX prelude with its defn
;; cases, loaded typed (the defn macro's native define) and captured by the Shen reader in the same
;; process, is applied to l2-diff.rkt's boundary arguments (each int type's bounds, 2^31-1 for a
;; 32-bit signed type; options as none and some of each); native must equal sir-eval (machine.shen's
;; sir.call over the S-IR) on every call, ERROR included. Twice, byte-identical. DX-1 edits only the
;; native side.
(define dx-modules '("c7" "kx"))
(define (suite-dx gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define dir (build-path gen "dx"))
  (define-values (ok out) (racket-run (R "compiler" "lang" "l2-diff.rkt") "dx" dir))
  (define props (build-path gen "g2s-sir-props.shen"))
  (call-with-output-file props #:exists 'truncate (lambda (o) (display (sir-props-text (read-table)) o)))
  (cond
    [(not ok) (bad! "l2-diff dx failed: ~a" (tail-lines out 8))]
    [else
     (for ([m dx-modules])
       (define (f ext) (build-path dir (format "dx-~a.~a" m ext)))
       (define mod (f "g2s.shen"))
       (define calls (string->number (cadr (or (regexp-match (pregexp (format "(?m:^DX-CORPUS ~a defns=[0-9]+ calls=([0-9]+)$)" m)) out) '(#f "0")))))
       (define-values (pp dp) (write-decls (read-table) mod gen))
       (define (leg k)
         (run-shen (append (append-map (lambda (x) (list "-l" (path->string (kernel-path x)))) kernel-files)
                           (list "-l" (path->string pp) "-e" "(tc +)" "-e" "(maxinferences 3000000)"
                                 "-l" (path->string (build-path gen "g2s-kernel-schemata.shen")) "-l" (path->string dp)
                                 "-e" "(tc -)" "-e" "(set g2s.active true)" "-e" "(tc +)" "-l" (path->string mod)
                                 "-e" "(tc -)" "-e" "(set g2s.active false)"
                                 "-l" (path->string (kernel-path "sir.shen"))
                                 "-l" (path->string (R "lang" "shen" "sir-eval" "machine.shen"))
                                 "-l" (path->string (R "lang" "shen" "sir-eval" "q.shen")) "-l" (path->string props)
                                 "-e" "(g2s.sir-begin)" "-l" (path->string mod) "-l" (path->string (f "data.shen"))
                                 "-e" (format "(q.dx-run ~s)" (path->string (f (format "out~a" k))))))
                   #:timeout 1200))
       (define legs (for/list ([k '(1 2)]) (call-with-values (lambda () (leg k)) list)))
       (define v1 (car (car legs))) (define v2 (car (cadr legs)))
       (define fns (file->lines (f "fns")))
       (printf "DX ~a source sha256=~a defns=~a calls=~a typing inferences=~a\n" m (file-sha mod) (length fns) calls (inferences (caddr (car legs))))
       (define verdict
         (cond
           [(not (and (eq? v1 'pass) (eq? v2 'pass)))
            (format "~a shen legs ~a/~a (G2S-R1)\n~a" (if (memq 'unknown (list v1 v2)) "UNKNOWN" "ERROR") v1 v2
                    (tail-lines (caddr (if (eq? v1 'pass) (cadr legs) (car legs))) 8))]
           [(not (equal? (file->bytes (f "out1")) (file->bytes (f "out2")))) "ERROR the two runs differ"]
           [else
            (define lines (file->lines (f "out1")))
            (define parsed (for/list ([l lines]) (regexp-match #px"^DX (\\S+) (.*) native=(.*) sir=(.*)$" l)))
            (define uncovered (for/list ([fn fns] #:unless (for/or ([p parsed]) (and p (equal? (cadr p) fn)))) fn))
            (define diff (for/list ([p parsed] [l lines] #:unless (and p (equal? (cadddr p) (car (cddddr p))))) l))
            (cond [(not (= (length lines) calls)) (format "ERROR ~a lines for ~a calls" (length lines) calls)]
                  [(pair? uncovered) (format "ERROR defns without a call: ~a" uncovered)]
                  [(and (equal? m "c7") (not (for/or ([l lines]) (regexp-match? #rx" some:2147483647 " l))))
                   "ERROR no 2^31-1 argument"]
                  [(pair? diff) (format "DIFFERENT ~a of ~a calls, first: ~a" (length diff) calls (car diff))]
                  [else (format "equal calls=~a errors-on-both=~a" calls (count (lambda (l) (regexp-match? #rx"native=ERROR sir=ERROR$" l)) lines))])]))
       (printf "DX ~a native-vs-sir-eval ~a\n" m verdict)
       (unless (regexp-match? #rx"^equal" verdict) (bad! "DX ~a native-vs-sir-eval ~a" m (car (string-split verdict "\n")))))])
  (reverse problems))

;; ---------------------------------------------------------------- L4 (G2S-10)
;; L4 end to end (G2S-DESIGN §2.5): sir-eval against the lowered ledger workers. Per machine of
;; specs/ledger.g2s.shen, on the seed-42 corpus (checks/oracle.rkt over the JSON spec writes
;; oracle-input; its sha256 must be the golden pin):
;;   c    compiler.rkt's kernel.c in the posix worker (worker_app.c + platform_posix.c, -O2), fed
;;        oracle-input on stdin, exit 0
;;   erl  the lowered module (erlc -Werror) replaying the frames through step/N, the arguments
;;        shaped by abi/0's `in` widths (no literal arity)
;; each byte-equal to sir-eval's output (one Shen run, G2S-R1). The target is sir-eval, not
;; oracle-expected: kir-interp (M1) moves the oracle and both workers together, and only sir-eval is
;; independent of the Racket front end. The legs run whatever the corpus pin says, so M1 is caught on
;; them, not on the pin alone. Lines: "L4 <machine> corpus|c-worker-vs-sir-eval|erl-worker-vs-sir-eval ...".
;; The C7 step machine leg waits for G2S-07.
(define l4-machines '((ledger "specs/ledger.json" "ledger_ref" "ledger-v1.sha256")
                      (ledger-v2 "specs/ledger-v2.json" "ledger_ref_v2" "ledger-v2.sha256")))
(define l4-erl-replay #<<ERL
try [Ms,In,Out]=init:get_plain_arguments(), M=list_to_atom(Ms),
 #{in:=W}=M:abi(), true=erlang:function_exported(M,step,length(W)),
 Take=fun T([],[],A)->lists:reverse(A); T([scalar|R],[X|Xs],A)->T(R,Xs,[X|A]);
          T([N|R],Xs,A) when is_integer(N)->{H,Ys}=lists:split(N,Xs),T(R,Ys,[list_to_tuple(H)|A]) end,
 Flat=fun(X) when is_tuple(X)->tuple_to_list(X); (X)->[X] end,
 {ok,B}=file:read_file(In),
 Rows=[begin Args=Take(W,[binary_to_integer(T)||T<-binary:split(L,<<" ">>,[global,trim_all])],[]),
         lists:join(" ",[integer_to_list(I)||X<-tuple_to_list(apply(M,step,Args)),I<-Flat(X)]) end
       || L<-binary:split(B,<<"\n">>,[global,trim_all])],
 ok=file:write_file(Out,[[R,"\n"]||R<-Rows]), halt(0)
catch C:E:S -> io:format(standard_error,"l4 erl replay: ~p:~p ~p~n",[C,E,S]), halt(1) end.
ERL
  )
;; run EXE with ARGS in the tree root, stdin from IN (else empty), stdout to OUT (else captured with
;; stderr): (values ok captured-text)
(define (run-cmd exe args #:in [in #f] #:out [out #f])
  (define err (open-output-string))
  (define o (if out (open-output-file out #:exists 'truncate) err))
  (define ok (parameterize ([current-directory (root)] [current-error-port err] [current-output-port o]
                            [current-input-port (if in (open-input-file in) (open-input-bytes #""))])
               (apply system* exe (map (lambda (a) (if (path? a) (path->string a) a)) args))))
  (when out (close-output-port o))
  (values ok (get-output-string err)))
(define (suite-l4 gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define src (R l0-source))
  (printf "L4 source ~a sha256=~a\n" l0-source (file-sha src))
  (define tools (for/hash ([t '("cc" "erlc" "erl")]) (values t (find-executable-path t))))
  (for ([(t p) tools] #:unless p) (bad! "L4 ~a not on PATH" t))
  (define built
    (for/list ([m l4-machines])
      (match-define (list name json mod pins) m)
      (define dir (build-path gen (format "l4-~a" name)))
      (define cdir (build-path dir "lowered"))
      (make-directory* cdir)
      (define-values (ok out) (racket-run (R "checks" "oracle.rkt") (R json) dir))
      (define corpus
        (cond [(not ok) (format "ERROR oracle.rkt: ~a" (tail-lines out 4))]
              [(equal? (assoc "oracle-input" (golden-pins pins)) (cons "oracle-input" (file-sha (build-path dir "oracle-input")))) "pinned"]
              [else "DIFFERENT from the pin"]))
      (printf "L4 ~a corpus ~a (oracle-input vs checks/golden/~a)\n" name corpus pins)
      (unless (equal? corpus "pinned") (bad! "L4 ~a corpus ~a" name corpus))
      (define-values (cok cout) (racket-run (R "compiler" "compiler.rkt") "--module" mod (R json) cdir (R "specs" "ledger-policy.rkt")))
      (unless cok (bad! "L4 ~a compile: ~a" name (tail-lines cout 6)))
      (define worker (build-path cdir "worker"))
      (define (leg exe args)
        (cond [(not (and ok cok exe)) (values #f "not run (no corpus, compile or tool)")]
              [else (run-cmd exe args)]))
      (define-values (wok wmsg)
        (leg (hash-ref tools "cc")
             (list "-std=c99" "-Wall" "-Wextra" "-Werror" "-O2" (format "-I~a" cdir) (format "-I~a" (R "worker"))
                   (R "worker" "worker_app.c") (R "worker" "platform_posix.c") "-o" worker)))
      (define c-rc
        (if wok (let-values ([(rok rmsg) (run-cmd worker '() #:in (build-path dir "oracle-input") #:out (build-path dir "c-out"))])
                  (if rok "exit 0" (format "exit non-zero ~a" (tail-lines rmsg 3))))
            (format "ERROR build: ~a" (tail-lines wmsg 4))))
      (define-values (eok emsg) (leg (hash-ref tools "erlc") (list "-Werror" "-o" cdir (build-path cdir (string-append mod ".erl")))))
      (define e-rc
        (cond [(not eok) (format "ERROR erlc: ~a" (tail-lines emsg 4))]
              [(not (hash-ref tools "erl")) "ERROR no erl"]
              [else (let-values ([(rok rmsg) (run-cmd (hash-ref tools "erl")
                                                      (list "-noshell" "-pa" cdir "-eval" l4-erl-replay "-extra" mod
                                                            (build-path dir "oracle-input") (build-path dir "erl-out")))])
                      (if rok "exit 0" (format "ERROR replay: ~a" (tail-lines rmsg 4))))]))
      (list name dir (and ok (cons name dir)) c-rc e-rc)))
  (define dirs (filter values (map caddr built)))
  (define-values (v who sout) (if (null? dirs) (values 'error #f "no corpus") (sir-eval-leg gen src dirs "shen-out")))
  (for ([b built])
    (match-define (list name dir _ c-rc e-rc) b)
    (for ([w (list (list "c-worker" "c-out" c-rc) (list "erl-worker" "erl-out" e-rc))])
      (match-define (list label f rc) w)
      (define res
        (cond [(not (eq? v 'pass)) (format "~a shen leg ~a (G2S-R1)\n~a" (if (eq? v 'unknown) "UNKNOWN" "ERROR") v (tail-lines sout 6))]
              [(not (file-exists? (build-path dir "shen-out"))) "ERROR no sir-eval output"]
              [else (let ([c (frames-cmp (build-path dir "shen-out") (build-path dir f))])
                      (cond [(not (equal? c "equal")) c]
                            [(equal? rc "exit 0") c]
                            [else (format "ERROR ~a" rc)]))]))
      (printf "L4 ~a ~a-vs-sir-eval ~a\n" name label res)
      (unless (equal? res "equal") (bad! "L4 ~a ~a-vs-sir-eval ~a" name label res))))
  (reverse problems))

;; ---------------------------------------------------------------- ledger (G2S-04c)
;; specs/ledger.g2s.shen against the K-IR v2 ledger specs of G2-18. Per machine, from dsl-read's typed
;; core (the source sha256 is printed, G2S-R4):
;;   core      kir-sig's sig of the core equals that of the .k2.json with the type slots erased (sig-erased,
;;             as suite core: the spec spells its types `cell`/`flag` where the .k2 says `Cell`/`Flag`
;;             (lint and dsl-read accept `(type Cell ...)`; whether the Shen reader and typecheck do is
;;             untested), the DSL flag is int 64 0..1 where the .k2 says int 8 unsigned 0..1, and
;;             dsl-read gives the selector no enum_open type; kir-sig erases both sides to the same
;;             bounds, so the sig is identical under that erasure only, per RATIFY's G2S-04c ruling;
;;             min/max stay compared, LG-2 below), the transition rows are equal? and kir-verify's
;;             checked clauses (compiler.rkt checked-ledger) are equal?
;;   artefact  compile-ledger of both, with specs/ledger-policy.rkt's rules as check-ledger.sh does:
;;             kernel.c, kir_abi.h, <mod>.erl and <mod>.rir byte-identical
;;   golden    checks/oracle.rkt over the core (written as JSON) gives the corpus pinned in
;;             checks/golden/ledger-v{1,2}.sha256 (the M1 kill through the DSL spec)
;; compiler.rkt is #lang rosette territory (kir-verify): it is loaded on demand, as suite q does.
(define ledger-machines
  '((ledger "specs/ledger.k2.json" "ledger_ref" "ledger-v1.sha256")
    (ledger-v2 "specs/ledger-v2.k2.json" "ledger_ref_v2" "ledger-v2.sha256")))
(define (suite-ledger gen)
  (define problems '())
  (define (bad! fmt . a) (set! problems (cons (apply format fmt a) problems)))
  (define src (R l0-source))
  (define compiler-fn (lambda (n) (dynamic-require (R "compiler" "compiler.rkt") n)))
  (define checked-ledger (compiler-fn 'checked-ledger))
  (define compile-ledger (compiler-fn 'compile-ledger))
  (define policy (dynamic-require (R "specs" "ledger-policy.rkt") 'rules))
  (define m (dsl-read-file src))
  (printf "LEDGER source ~a sha256=~a\n" l0-source (sir-module-sha256 m))
  (define mc (sir-core-machines (dsl-core m)))
  (for ([lm ledger-machines])
    (match-define (list name k2-path mod pins) lm)
    (define core (cdr (or (assq name mc) (error 'ledger "no machine ~a in ~a" name l0-source))))
    (define k2 (call-with-input-file (R k2-path) read-json))
    (define (cmp a b) (if (equal? a b) "equal" "DIFFERENT"))
    (define (try thunk) (with-handlers ([exn:fail? (lambda (e) (list 'error (exn-message e)))]) (thunk)))
    (define sig= (cmp (try (lambda () (sig-erased (parse-signature core)))) (try (lambda () (sig-erased (parse-signature k2))))))
    (define rows= (cmp (hash-ref core 'transitions #f) (hash-ref k2 'transitions)))
    (define cl= (cmp (try (lambda () (checked-ledger core))) (try (lambda () (checked-ledger k2)))))
    (printf "LEDGER ~a core vs ~a sig=~a transitions=~a clauses=~a\n" name k2-path sig= rows= cl=)
    (unless (equal? (list sig= rows= cl=) '("equal" "equal" "equal"))
      (bad! "LEDGER ~a: the typed core differs from ~a (sig ~a, transitions ~a, clauses ~a)" name k2-path sig= rows= cl=))
    ;; artefact
    (define dir (build-path gen (format "ledger-~a" name)))
    (define-values (dd dk) (values (build-path dir "dsl") (build-path dir "k2")))
    (define built (try (lambda () (compile-ledger core dd mod policy) (compile-ledger k2 dk mod policy) #t)))
    (for ([f (list "kernel.c" "kir_abi.h" (string-append mod ".erl") (string-append mod ".rir"))])
      (define v (if (eq? built #t)
                    (cmp (file->bytes (build-path dd f)) (file->bytes (build-path dk f)))
                    (format "ERROR ~a" (cadr built))))
      (printf "LEDGER ~a artefact ~a ~a\n" name f v)
      (unless (equal? v "equal") (bad! "LEDGER ~a artefact ~a ~a" name f v)))
    ;; golden
    (define spec-file (build-path dir "core.json"))
    (call-with-output-file spec-file #:exists 'truncate (lambda (o) (write-json core o)))
    (define odir (build-path dir "oracle"))
    (make-directory* odir)
    (define-values (ok out) (racket-run (R "checks" "oracle.rkt") spec-file odir))
    (define golden
      (if (not ok) (format "ERROR oracle.rkt: ~a" (tail-lines out 4))
          (let ([bad (for/list ([f '("oracle-input" "oracle-expected")]
                                #:unless (equal? (assoc f (golden-pins pins)) (cons f (file-sha (build-path odir f)))))
                       f)])
            (if (null? bad) "equal" (format "DIFFERENT ~a" (string-join bad " "))))))
    (printf "LEDGER ~a golden ~a (oracle over the DSL core vs checks/golden/~a)\n" name golden pins)
    (unless (equal? golden "equal") (bad! "LEDGER ~a golden ~a" name golden)))
  (reverse problems))

;; ---------------------------------------------------------------- mutants
;; each patch must turn the named suite red on a scratch copy of the tree
(define mutants
  '(("KX-1" kx) ("KX-2" kx) ("EM-LP1" kx) ("SG-1" kx) ("DF-1" kx) ("SM-0" int64) ("TXT-1" text)
    ("PR-1" printer) ("KS-1" sound) ("KS-2" sound)
    ;; G2S-03c: the DML assign typing, the page-query keyset requirement, the respond header typing
    ("KX-3" kx) ("KX-4" kx) ("KX-5" kx)
    ;; G2S-03c rev 2: DML value name resolution (input-first, body binders) and the trailing-clause check
    ("KX-6" kx) ("KX-7" kx) ("KX-8" kx)
    ;; G2S-03c rev 3 (DECIDE 2026-12-10b): KX-6 is now column-first restored, KX-9 in-scope-first; the
    ;; read-page (qpage T) premise and the map (prow T) binding
    ("KX-9" kx) ("KX-10" kx) ("KX-11" kx)
    ;; G2S-03c rev 4: the on-arm sql-err binder in scope, the map row binder hygienic, the g2s-decl.rkt
    ;; page-row-table agreement check
    ("KX-12" kx) ("KX-13" kx) ("KX-14" kx)
    ;; G2S-03b stage b-kir: KIR-1 (Shen side, permissive: g2s-decl drops the int width check),
    ;; KIR-2 (Shen side, strict: g2s-decl refuses enum storage int), KIR-3 (Racket side: kir-sig
    ;; drops the width check), each red on suite kir's twins
    ("KIR-1" kir) ("KIR-2" kir) ("KIR-3" kir)
    ;; G2S-03b stage b-q: QX-1 (Shen permissive: the left-join ON reads the right alias NULL-extended),
    ;; QX-2 (Shen permissive: select field names unchecked), QX-3 (Shen permissive: duplicate query
    ;; params unchecked), KX-1 and KX-2 on suite q's is-null / anti-join twins (Shen permissive and
    ;; strict), and QM-28 (the q-rules oracle side: q-core stops deriving the left-join NULL extension)
    ("QX-1" q) ("QX-2" q) ("QX-3" q) ("KX-1" q) ("KX-2" q) ("QM-28" q)
    ;; G2S-03b stage b-eff: EM-LP1 (Shen permissive: legacy-in-tx without the port's legacy-phase),
    ;; EM-LP1-rkt (the protocol-rules oracle side, G2-29), EFX-1 (Shen permissive: a post-commit emit
    ;; at out, before any commit, EM-01) and EFX-2 (Shen strict: a post-commit emit also needs the
    ;; port's legacy-phase), each red on suite eff's twins
    ("EM-LP1" eff "(?m:^RED lp1-fail: Shen pass, Racket reject)")
    ("EM-LP1-rkt" eff "(?m:^RED lp1-fail: Shen reject, Racket pass)")
    ("EFX-1" eff "(?m:^RED em01-notx-fail: Shen pass, Racket reject)" "(?m:^RED em01-before-fail: Shen pass, Racket reject)")
    ("EFX-2" eff "(?m:^RED em01-pass: Shen reject, Racket pass)")
    ;; G2S-03b stage b-op: OPX-1 (Shen permissive: a let-port at (in D) needs only the pre-tx phase),
    ;; OPX-2 (Shen strict: no rollback-to rule at (err D)) and EM-03op (the op-elab oracle side: the
    ;; use-site EM-03 dropped), each red on suite op's twins
    ("OPX-1" op "(?m:^RED letport-phase-fail: Shen pass, Racket reject)")
    ("OPX-2" op "(?m:^RED a6-pass: Shen reject, Racket pass)" "(?m:^RED cooc-pass: Shen reject, Racket pass)")
    ;; (EM-03op: op-elab then fails the let-port's Port request at slot-link, not at EM-03; the twin's
    ;; site integrity catches it)
    ("EM-03op" op "(?m:^RED em03-fail: fail twin at em03, op-elab reject slot-link)")
    ;; G2S-07 (RATIFY W5, k-dry-no-outer option (a)): OPX-3 (Shen permissive: the dry leg typed only
    ;; under (outer-tx), as before the ruling), red on suite op's dry-noouter-fail twin
    ("OPX-3" op "(?m:^RED dry-noouter-fail: Shen pass, Racket reject)")
    ;; G2S-07 phase-index twin: OE-ERR1 (op-elab admits a statement at (err D)), red on errphase-dml-fail
    ("OE-ERR1" op "(?m:^RED errphase-dml-fail: Shen reject, Racket pass)")
    ;; G2S-04a: G-READ (dsl-read drops an and conjunct; the Shen reader reverses enum cases; dsl-read
    ;; swaps a defn's first two clauses; dsl-read's printer nests a 3-conjunct and) and the bridge
    ;; (the type-error text, the inference-budget mapping, the sentinel requirement dropped)
    ("RD-1" gread) ("RD-2" gread) ("RD-3" gread) ("RD-7" gread) ("SB-1" bridge) ("SB-2" bridge) ("SB-3" bridge)
    ;; G2S-04b: dsl-read's typed core (coverage dropped; the call-cycle check dropped; the K-IR
    ;; availability check dropped), each red on suite core's controls
    ("RD-4" core) ("RD-5" core) ("DV-1" core)
    ;; G2S-05: L0. Each must be red on the leg it targets (the listed lines must all appear):
    ;; SM-0 (raw + in k.add) and SM-0F (number-parsed frames) at frame 0 or 1; SM-1 (le as k.lt in
    ;; sir-eval) on the Shen leg only; EL-1 (the typed core drops a conjunct) on the dsl-read leg only;
    ;; reverse M1 (kir-interp's <= as <): the Shen oracle reports the mismatch with the K-IR oracle.
    ("SM-0" l0 "(?m:^L0 ledger shen-vs-oracle DIFFERENT first-frame=[01]$)")
    ("SM-0F" l0 "(?m:^L0 ledger shen-vs-oracle DIFFERENT first-frame=[01]$)")
    ("SM-1" l0 "(?m:^L0 ledger shen-vs-oracle DIFFERENT)" "(?m:^L0 ledger dsl-kstep-vs-oracle equal$)")
    ("EL-1" l0 "(?m:^L0 ledger-v2 dsl-kstep-vs-oracle DIFFERENT)" "(?m:^L0 ledger-v2 shen-vs-oracle equal$)")
    ("M1" l0 "(?m:^L0 ledger shen-vs-oracle DIFFERENT)" "(?m:^L0 ledger golden DIFFERENT)")
    ;; G2S-05b: L1. SM-1 on the Shen leg (both K-IR legs agree, sir-eval differs); EL-2 on the K-IR leg
    ;; (the elaborator's codes in string order: the codec-encoded leg differs, the elaborator-encoded
    ;; control leg stays equal to sir-eval, the two spellings stay identical); l1noop must survive
    ("SM-1" l1 "(?m:^L1 typed-rp shen-vs-kir DIFFERENT)" "(?m:^L1 typed-rp shen-vs-kir-elab-enc DIFFERENT)")
    ("EL-2" l1 "(?m:^L1 typed-rp shen-vs-kir DIFFERENT)" "(?m:^L1 typed-rp shen-vs-kir-elab-enc equal$)"
     "(?m:^L1 typed-rp identity types=equal sig=equal transitions=equal clauses=equal$)")
    ("l1noop" l1 survive)
    ;; G2S-10: L4. M1 (kir-interp's <= as <) moves kernel.c and the .erl together: both worker legs
    ;; differ from sir-eval. M8 (lower-erl prints le as <) is Erlang only: the erl leg differs, the C
    ;; leg stays equal.
    ("M1" l4 "(?m:^L4 ledger c-worker-vs-sir-eval DIFFERENT)" "(?m:^L4 ledger erl-worker-vs-sir-eval DIFFERENT)")
    ("M8" l4 "(?m:^L4 ledger erl-worker-vs-sir-eval DIFFERENT)" "(?m:^L4 ledger c-worker-vs-sir-eval equal$)")
    ;; G2S-04c: M1 through the DSL spec (the oracle over dsl-read's core misses the v1 and v2 golden
    ;; pins); LG-1, a one-token guard edit in specs/ledger.g2s.shen (withdraw's le as lt), red on the
    ;; core comparison
    ("M1" ledger "(?m:^LEDGER ledger golden DIFFERENT)" "(?m:^LEDGER ledger-v2 golden DIFFERENT)")
    ("LG-1" ledger "(?m:^LEDGER ledger core vs specs/ledger.k2.json sig=equal transitions=DIFFERENT clauses=DIFFERENT$)")
    ;; RATIFY G2S-04c ruling, condition 2: LG-2 (flag's (max 1) as (max 2) in specs/ledger.g2s.shen) is
    ;; red on the erased sig of both machines, so that comparison is not vacuous
    ("LG-2" ledger "(?m:^LEDGER ledger core vs specs/ledger.k2.json sig=DIFFERENT transitions=equal clauses=equal$)"
            "(?m:^LEDGER ledger-v2 core vs specs/ledger-v2.k2.json sig=DIFFERENT transitions=equal clauses=equal$)")
    ;; G2S-06′a: L2 and DX. SM-3 (sir-eval's Kleene or drops U: U or F read as F) is red on the L2
    ;; supplement (or_null_not, NOT over an or with a NULL cell; checks/qnull has no NOT over an or);
    ;; SM-4 (the identity counter rolled back with the transaction) on the transaction corpus;
    ;; SM-5 (contains(NULL, p) read as F) on the contains corpus; the reverse QM-00 (q-interp's Kleene
    ;; AND as OR) is caught by sir-eval on the NULL corpus; DX-1 (the defn macro's native add as k.sub,
    ;; the S-IR unchanged) is red on the C7 defns.
    ("SM-3" l2 "(?m:^L2 l2supp shen-vs-q-interp DIFFERENT)")
    ("SM-4" l2 "(?m:^L2 qtx shen-vs-q-interp DIFFERENT)")
    ("SM-5" l2 "(?m:^L2 qcoll shen-vs-q-interp DIFFERENT)")
    ("QM-00" l2 "(?m:^L2 qnull shen-vs-q-interp DIFFERENT)")
    ("DX-1" dx "(?m:^DX c7 native-vs-sir-eval DIFFERENT)")
    ;; G2S-06′b: SM-K1 (the keyset NULL-tail step flipped) is red on the pagination corpus
    ;; (asc_high_fwd, NULL last, from a non-NULL cursor)
    ("SM-K1" l2 "(?m:^L2 qpage shen-vs-q-interp DIFFERENT)")
    ;; G2S-07: L3. SM-6 (sir-eval reads a NULL lock answer as acquired) is red on the as-is cases (the
    ;; busy-422 shape: the gate on, GET_LOCK NULL); EL-3 (op-elab continues an op tx's body past its
    ;; commit, so dev-4224's post-commit emit comes before any commit) is red on the machine walk
    ("SM-6" l3 "(?m:^L3 as-is shen-vs-loop DIFFERENT [0-9]+ of [0-9]+ cases, first case=[0-9]+ \\S+-lnull )")
    ("EL-3" l3 "(?m:^L3-PROTOCOL dev-4224 programs=[0-9]+ em01=[1-9][0-9]*$)" "(?m:^RED l3-loop prep dev-4224 failed)")
    ;; G2S-08′: X2 (inv-x1's query elaboration drops q-max-pseq-visible's state conjunct; n3 stays
    ;; EXPECTED-FAIL under it, the Recheck's C16 note) and X3 (implies read as and, in inv-x1's claim
    ;; reading, INV-M2, and in inv.shen's, INV-S1)
    ("INV-M1" inv "(?m:^X2 q-max-pseq-visible DIFFERENT$)")
    ("INV-M2" l3 "(?m:^L3 as-is shen-vs-loop DIFFERENT [0-9]+ of [0-9]+ cases, first case=[0-9]+ \\S+ line [0-9]+\n  loop +\"X3 )")
    ("INV-S1" l3 "(?m:^L3 as-is shen-vs-loop DIFFERENT [0-9]+ of [0-9]+ cases, first case=[0-9]+ \\S+ line [0-9]+\n  loop +\"X3 )")
    ;; G2S-08′ review: X1-OP, run-op against the loop. INV-M6: a response no longer rolls back the open
    ;; transactions (the dry outer one included); INV-M7: an INSERT no longer checks the tenant-param
    ;; unique index; INV-M8: the identity draw does not advance (the new id is the counter's value)
    ("INV-M6" x1op "(?m:^X1-OP as-is [0-9]+ \\S+-d1-\\S+ DIFFERENT )" "(?m:^RED X1-OP as-is DIFFERENT)")
    ("INV-M7" x1op "(?m:^X1-OP as-is\\+name-index [0-9]+ \\S+ DIFFERENT )" "(?m:^RED X1-OP as-is\\+name-index DIFFERENT)")
    ("INV-M8" x1op "(?m:^X1-OP as-is [0-9]+ \\S+ DIFFERENT .*counter issue)")))
(define (racket-exe)
  (define e (find-system-path 'exec-file))
  (or (and (absolute-path? e) e) (find-executable-path e) (error 'g2s-kx "cannot locate the racket executable ~a" e)))
(define (suite-mutants) (mutant-problems (run-mutants mutants)))

;; ---------------------------------------------------------------- parallel runner
;; Suites and mutants run as child processes of this script, at most (jobs) at once. Each mutant
;; job is exactly the serial procedure: a scratch copy of the tree, ONE patch, a child run of its
;; suite, killed = the child ran to completion, reported RED and matched every signature. The kill
;; criterion is never looser than a serial run: a kill whose child output carries a wall-clock kill
;; (SHEN-BOUND-TIMEOUT, from shen-bridge's run-bounded) is re-run alone afterwards and that serial
;; run decides. Output is printed in the declared order, so the log does not depend on scheduling.
(define (jobs)
  (define (num e) (let ([v (and e (string->number e))]) (and (exact-positive-integer? v) v)))
  (or (num (getenv "G2S_JOBS")) (min 6 (or (num (getenv "NIX_BUILD_CORES")) (processor-count)))))
;; f over xs with at most n running at once; results in input order (an exception -> its message)
(define (pool-map n f xs)
  (define sema (make-semaphore n))
  (define boxes (for/list ([x xs]) (box #f)))
  (define ths
    (for/list ([x xs] [bx boxes])
      (thread (lambda ()
                (call-with-semaphore sema
                  (lambda () (set-box! bx (with-handlers ([exn:fail? (lambda (e) (list 'exn (exn-message e)))]) (f x)))))))))
  (for-each thread-wait ths)
  (map unbox boxes))
(define timeout-rx #rx"(?m:^SHEN-BOUND-TIMEOUT )")
;; a child racket on this script (or a copy of it) -> (values exit-code output) with stderr merged
(define (run-child dir script args)
  (parameterize ([current-directory dir])
    (run-bounded (racket-exe) (cons (path->string script) args) 14400)))
;; one mutant, as the serial procedure -> (list m status output) where status is
;; killed | survived | patch-failed
(define (run-mutant m)
  (define dir (make-temporary-directory "g2s-mut-~a"))
  (dynamic-wind
   void
   (lambda ()
     (for ([d '("lang" "compiler" "checks" "specs" "worker")] #:when (directory-exists? (R d)))
       (copy-directory/files (R d) (build-path dir d)))
     ;; the check's source is a read-only store path: make the copy writable
     (for ([f (in-directory dir)]) (file-or-directory-permissions f (if (directory-exists? f) #o755 #o644)))
     (define-values (pc pout)
       (parameterize ([current-directory dir])
         (run-bounded (find-executable-path "patch")
                      (list "--batch" "-s" "-p1" "-i" (path->string (R "checks" "mutants" (string-append (car m) ".patch")))) 120)))
     (cond
       [(not (eqv? pc 0)) (list m 'patch-failed pout)]
       [else
        ;; red = the child ran the suite to completion and reported RED (an exec failure or a crash
        ;; is not a kill)
        (define-values (code out) (run-child dir (build-path dir "compiler" "lang" "g2s-kx.rkt") (list "--suite" (symbol->string (cadr m)))))
        (define red (and (regexp-match? #rx"(?m:^g2s-kx: RED)" out)
                         (for/and ([rx (cddr m)] #:when (string? rx)) (regexp-match? (pregexp rx) out))))
        ;; a survivor must have finished GREEN (a crash is neither killed nor survived)
        (list m (cond [red 'killed] [(regexp-match? #rx"(?m:^g2s-kx: GREEN)" out) 'survived] [else 'crashed]) out)]))
   (lambda () (delete-directory/files dir #:must-exist? #f))))
;; the serial re-check of kills that saw a wall-clock kill
(define (recheck-mutants rs)
  (for/list ([r rs])
    (if (and (eq? (cadr r) 'killed) (regexp-match? timeout-rx (caddr r)))
        (let ([r2 (run-mutant (car r))]) (list (car r) (cadr r2) (caddr r2) 'rechecked))
        r)))
(define (run-mutants ms) (recheck-mutants (pool-map (jobs) run-mutant ms)))
(define (survive-canary? m) (and (memq 'survive (cddr m)) #t))   ; a no-op canary: must NOT be killed
(define (mutant-problems rs)
  (for/list ([r rs]
             #:unless
             (let ([m (car r)] [st (cadr r)])
               (printf "MUTANT ~a (~a): ~a~a\n" (car m) (cadr m)
                       (case st [(patch-failed) "PATCH-FAILED"] [(killed) "killed"] [(crashed) "CRASHED"]
                         [else (if (survive-canary? m) "NOT KILLED (canary, as required)" "SURVIVED")])
                       (if (memq 'rechecked r) " (serial re-check after a wall-clock kill)" ""))
               (eq? st (if (survive-canary? m) 'survived 'killed))))
    (if (survive-canary? (car r))
        (format "canary ~a was not NOT KILLED by suite ~a (~a)" (car (car r)) (cadr (car r)) (cadr r))
        (format "mutant ~a not killed by suite ~a" (car (car r)) (cadr (car r))))))

;; measured serial seconds per suite (2026-12-13, quiet machine): only the start order uses them
(define suite-cost
  '((l2 . 90) (dx . 60) (l3 . 160) (inv . 60) (x1op . 60) (l0 . 131) (l1 . 70) (l4 . 115) (ledger . 72) (kx . 50) (q . 27) (eff . 27) (op . 30) (kir . 21) (gread . 17) (doc . 13)
    (int64 . 9) (sound . 9) (core . 8) (c7 . 6) (printer . 5) (bridge . 5) (text . 4) (version . 3)))
(define (cost-of s) (cond [(assq s suite-cost) => cdr] [else 30]))
;; every suite of `all` (but mutants) as a child, and every mutant, in one pool, costliest first.
;; -> problems, after printing each suite's output and each mutant's line in the declared order
(define (run-all-parallel all)
  (define suites (remq 'mutants all))
  (define tasks (append (for/list ([s suites]) (cons 'suite s)) (for/list ([m mutants]) (cons 'mutant m))))
  (define (cost t) (if (eq? (car t) 'suite) (cost-of (cdr t)) (cost-of (cadr (cdr t)))))
  (define order (sort tasks > #:key cost))
  (define me (build-path here-dir "g2s-kx.rkt"))
  (define (run t)
    (if (eq? (car t) 'suite)
        (let-values ([(code out) (run-child (current-directory) me (list "--suite" (symbol->string (cdr t)) "--root" (path->string (root))))])
          (list t code out))
        (list t (run-mutant (cdr t)))))
  (define done (pool-map (jobs) run order))
  ;; done is in `order` order; a job that raised is (exn MSG)
  (define (result-of t)
    (define r (for/first ([o order] [d done] #:when (equal? o t)) d))
    (if (and (pair? r) (equal? (car r) t)) (cdr r) (list 'exn (format "~s" r))))
  (define (suite-problems s)
    (define r (result-of (cons 'suite s)))
    (match r
      [(list code out)
       (display out)
       (define reds (regexp-match* #rx"(?m:^RED (.*)$)" out #:match-select cadr))
       (cond [(regexp-match? #rx"(?m:^g2s-kx: (GREEN|RED))" out)
              (if (and (pair? reds) (regexp-match? timeout-rx out))
                  ;; a red suite that saw a wall-clock kill is run once more alone; that run decides
                  (let-values ([(c2 o2) (run-child (current-directory) me (list "--suite" (symbol->string s) "--root" (path->string (root))))])
                    (printf "SUITE ~a: serial re-run after a wall-clock kill\n" s) (display o2)
                    (if (regexp-match? #rx"(?m:^g2s-kx: (GREEN|RED))" o2)
                        (regexp-match* #rx"(?m:^RED (.*)$)" o2 #:match-select cadr)
                        (list (format "suite ~a: child did not finish (exit ~a)" s c2))))
                  reds)]
             [else (list (format "suite ~a: child did not finish (exit ~a)" s code))])]
      [(list 'exn msg) (list (format "suite ~a: ~a" s msg))]))
  (define sp (append* (map suite-problems suites)))
  (define mrs (recheck-mutants
               (for/list ([m mutants])
                 (match (result-of (cons 'mutant m))
                   [(list (? list? r)) r]
                   [other (list m 'survived (format "~s" other))]))))
  (append sp (if (memq 'mutants all) (mutant-problems mrs) '())))

(module+ main
  (define suite #f)
  (define module-file #f)
  (define imports '())
  (command-line #:program "g2s-kx"
                #:once-each
                [("--suite") s "run one suite" (set! suite (string->symbol s))]
                [("--root") d "tree root" (root (simplify-path (path->complete-path d)))]
                [("--module") f "type one module (the typecheck command, G2S-11)" (set! module-file f)]
                #:multi
                [("--import") f "with --module: a module it imports (prepended, in order)" (set! imports (append imports (list f)))])
  (when module-file
    (define gen (gen-dir!))
    (define-values (v who n out) (type-module (import-closed-module module-file imports gen) gen))
    (delete-directory/files gen)
    (unless (eq? v 'pass) (displayln (tail-lines out 15)))
    (printf "g2s-typecheck: ~a verdict=~a~a inferences=~a (maxinferences 3000000)\n"
            module-file v (if who (format " rejector=~a" who) "") n)
    (exit (if (eq? v 'pass) 0 1)))
  (define gen (gen-dir!))
  (define all '(version kx kir q eff op c7 doc int64 text printer sound gread bridge core l0 l1 l4 ledger l2 dx l3 inv x1op mutants))
  (define problems
    (if (and (not suite) (> (jobs) 1))
     (run-all-parallel all)
    (append*
     (for/list ([s (if suite (list suite) all)])
       (case s
         [(version) (suite-version)]
         [(kx) (suite-kx gen)]
         [(kir) (suite-kir gen)]
         [(q) (suite-q gen)]
         [(eff) (suite-eff gen)]
         [(op) (suite-op gen)]
         [(c7) (suite-c7 gen)]
         [(doc) (suite-doc gen)]
         [(int64) (value-diff "int64" (int64-cases) '("int64.shen"))]
         [(text) (value-diff "text" (text-cases) '("int64.shen" "text.shen"))]
         [(printer) (suite-printer gen)]
         [(sound) (suite-sound gen)]
         [(gread) (suite-gread gen)]
         [(bridge) (suite-bridge gen)]
         [(core) (suite-core gen)]
         [(l0) (suite-l0 gen)]
         [(l1) (suite-l1 gen)]
         [(l4) (suite-l4 gen)]
         [(ledger) (suite-ledger gen)]
         [(l2) (suite-l2 gen)]
         [(dx) (suite-dx gen)]
         [(l3) (suite-l3 gen)]
         [(inv) (suite-inv gen)]
         [(x1op) (suite-x1op gen)]
         [(mutants) (suite-mutants)]
         [else (list (format "unknown suite ~a" s))])))))
  (delete-directory/files gen)
  (for ([p problems]) (printf "RED ~a\n" p))
  (printf "g2s-kx: ~a\n" (if (null? problems) "GREEN" (format "RED (~a)" (length problems))))
  (exit (if (null? problems) 0 1)))
(require racket/cmdline)

(module+ test
  (require rackunit)
  ;; the G2S-R1 verdict mapping and the bound moved to shen-bridge.rkt's tests (G2S-04a)
  ;; the differential case generators include the boundaries
  (check-true (for/or ([c (int64-cases)]) (equal? (cadr c) (number->string (- (expt 2 63))))))
  (check-true (for/or ([c (int64-cases)]) (equal? (cadr c) "RANGE")))
  (check-true (for/or ([c (text-cases)]) (string-contains? (car c) "\U1F600")))
  ;; G2S-05b: a no-op canary must be NOT KILLED (survived, the suite GREEN); killed or crashed is red
  (check-equal? (mutant-problems (list (list '("l1noop" l1 survive) 'survived ""))) '())
  (check-equal? (length (mutant-problems (list (list '("l1noop" l1 survive) 'killed "")))) 1)
  (check-equal? (length (mutant-problems (list (list '("l1noop" l1 survive) 'crashed "")))) 1)
  (check-equal? (length (mutant-problems (list (list '("SM-1" l1 "x") 'survived "")))) 1)
  (check-not-false (assoc "l1noop" mutants))
  (check-equal? (sir->string '(and a "\u00e9" 7)) "(and a (text 233) 7)")
  ;; G2S-03b b-kir, the Shen-free half: kir-sig verdicts on the twin skeleton, the site extraction,
  ;; and suite kir's structure check over lang/shen/kx/kir/twins.rktd (dispositions = kir-sig's sites,
  ;; every twin's kir-sig verdict matching its role and site, neighbours, known divergences)
  (define (kv . a) (call-with-values (lambda () (kir-verdict (apply kir-spec a))) list))
  (check-equal? (kv (hasheq) '(out "nosuch" 1)) (list 'reject "type" "signature.output.fields[0].type names unknown type \"nosuch\""))
  (check-equal? (car (kv (hasheq 'x (hasheq 'int (hasheq 'bits 8 'signed #t))) '(out "x" 127))) 'pass)
  (check-equal? (cadr (kv (hasheq 'x (hasheq 'int (hasheq 'bits 8 'signed #t))) '(out "x" 128))) "range")
  (check-equal? (car (kv (hasheq 'o (hasheq 'enum_open '("a" "b"))) '(sel "o" ("a" "b")))) 'pass)
  (check-equal? (car (kv (hasheq 'o (hasheq 'enum_open '("a" "b"))) '(sel "o" ("b" "a")))) 'reject)
  (check-equal? (car (call-with-values (lambda () (kir-verdict 7)) list)) 'reject)
  (check-true (regexp-match? (site-rx "unique! ~a enum spelling") "duplicate types.st enum spelling \"on\""))
  (check-false (regexp-match? (site-rx "~a min/max leave the int range ~a..~a") "x has min 5 > max 4"))
  (define sites (kir-sig-sites (R "compiler" "kir-sig.rkt")))
  (check-true (>= (length sites) 40))
  (check-not-false (member '("type" "~a names unknown type ~s") sites))
  (check-not-false (member '("enum" "unique! ~a enum spelling") sites))
  (check-equal? (kir-twin-structure (read-twins)) '())
  ;; G2S-03b b-q, the Shen-free half: q-rules verdicts on the twins, the site extraction, the derived
  ;; schema, and a vacuous corpus is red (a fail twin whose Q-IR q-rules accepts; a site dropped)
  (define qL (read-q-twins))
  (check-equal? (q-twin-structure qL) '())
  (check-not-false (member '("no-is-null-on-not-null" "is-null / not-null on NOT NULL column ~a (derived nullability)") (q-rules-sites)))
  (check-not-false (member '("schema-check" "q-core: unknown column: ~a") (q-rules-sites)))
  (check-equal? (hash-ref (car (hash-ref (q-schema-of "(type u (newtype (int 8 signed)))\n(table t (db fg_config) (columns (a u null)))") 'tables)) 'columns)
                (list (hasheq 'name "a" 'type "int" 'not_null #f)))
  (let* ([cs (cdr (assq 'cases qL))]
         [L2 (map (lambda (e) (if (eq? (car e) 'cases)
                                   (cons 'cases (map (lambda (c) (if (eq? (car c) 'isnull-nn-fail) (list-set c 5 '(filter (is-null "pseq") (scan "issue"))) c)) cs))
                                   e)) qL)]
         [L3 (map (lambda (e) (if (eq? (car e) 'dispositions) (cons 'dispositions (cddr e)) e)) qL)])
    (check-true (ormap (lambda (p) (regexp-match? #rx"isnull-nn-fail: fail twin" p)) (q-twin-structure L2)))
    (check-true (ormap (lambda (p) (regexp-match? #rx"do not equal the q-rules typing path" p)) (q-twin-structure L3))))
  ;; G2S-03b b-eff, the Shen-free half: Racket verdicts on the twins, the site extraction (needs
  ;; sited by its literal phase), and a vacuous corpus is red (a fail twin whose tokens Racket
  ;; accepts; a site dropped; an emit token that is not the S-IR's)
  (define eL (read-eff-twins))
  (check-equal? (eff-twin-structure eL) '())
  (check-not-false (member '("effect-phase" "emit ~a ~a at legacy_in_tx: the port declares no legacy_phase in_tx (EM-LP1)") (eff-sites)))
  (check-not-false (member '("effect-phase" "emit ~a ~a at in_tx: outside a transaction") (eff-sites)))
  (check-not-false (member '("port-delivery" "~a: kind ~a needs delivery (EM-08)") (eff-sites)))
  (let* ([set-case (lambda (name f) (map (lambda (e) (if (eq? (car e) 'cases) (cons 'cases (map (lambda (c) (if (eq? (car c) name) (f c) c)) (cdr e))) e)) eL))]
         [L2 (set-case 'em01-fail (lambda (c) (list-set c 5 '(("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_post" "created" "post_commit")))))]
         [L3 (map (lambda (e) (if (eq? (car e) 'dispositions) (cons 'dispositions (cddr e)) e)) eL)]
         [L4 (set-case 'em01-pass (lambda (c) (list-set c 4 '(("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_legacy" "created" "post_commit")))))])
    (check-true (ormap (lambda (p) (regexp-match? #rx"em01-fail: fail twin" p)) (eff-twin-structure L2)))
    (check-true (ormap (lambda (p) (regexp-match? #rx"do not equal the rejection sites of effect-sig" p)) (eff-twin-structure L3)))
    (check-true (ormap (lambda (p) (regexp-match? #rx"em01-pass: the emit tokens" p)) (eff-twin-structure L4))))
  ;; G2S-03b b-op, the Shen-free half: op-elab verdicts on the twins, the site extraction (stop
  ;; reasons as respond sites, repeated pairs once), the eff hand tokens against op-elab's programs,
  ;; and a vacuous corpus is red (a fail twin op-elab accepts; a site dropped; a wrapper twin whose
  ;; inner text is not the reason's; an eff token program op-elab does not elaborate)
  (define oL (read-op-twins))
  (check-equal? (op-twin-structure oL) '())
  (check-not-false (member '("respond" "~a: A6: an (on (sql-err s)) arm that continues must start with rollback-to (dry=~a)") (op-sites)))
  (check-not-false (member '("phase" "~a: ~a on ~s") (op-sites)))
  (check-false (member '("respond" "~a: ~a (dry=~a)") (op-sites)))
  (check-equal? (length (filter (lambda (x) (equal? x '("scope" "~a: unbound name ~a"))) (op-sites))) 1)
  (let-values ([(ps n k) (eff-tokens-vs-op-elab (read-eff-twins))])
    (check-equal? ps '())
    (check-true (>= n 20) (format "eff hand token programs compared with op-elab: ~a (not elaborated ~a)" n k))
    ;; the pinned eff-not-elaborated set (RATIFY W5 ruling): exact, and compared = total - pinned
    (check-equal? (eff-not-elaborated-problems (read-eff-twins) n k) '())
    (check-true (pair? (eff-not-elaborated-problems (read-eff-twins) n (cdr k))) "a pinned name op-elab now elaborates is red")
    (check-true (pair? (eff-not-elaborated-problems (read-eff-twins) (sub1 n) k)) "compared != total - pinned is red"))
  (let* ([set-case (lambda (L name f) (map (lambda (e) (if (eq? (car e) 'cases) (cons 'cases (map (lambda (c) (if (eq? (car c) name) (f c) c)) (cdr e))) e)) L))]
         [L2 (set-case oL 'lockout-fail (lambda (c) (list-set c 4 (string-replace (list-ref c 4) "(lock got lk p) (tx" "(tx (lock got lk p)"))))]
         [L3 (map (lambda (e) (if (eq? (car e) 'dispositions) (cons 'dispositions (cddr e)) e)) oL)]
         [L4 (set-case oL 'phase-intx-fail (lambda (c) (list-set c 5 "outside a transaction")))]
         [E2 (set-case eL 'em01-pass (lambda (c) (list-set c 4 '(("sql-begin" "t1") ("emit" "ev_post" "created" "post_commit") ("sql-commit" "t1")))))])
    (check-true (ormap (lambda (p) (regexp-match? #rx"lockout-fail: fail twin" p)) (op-twin-structure L2)))
    (check-true (ormap (lambda (p) (regexp-match? #rx"do not equal the rejection sites of op-elab" p)) (op-twin-structure L3)))
    (check-true (ormap (lambda (p) (regexp-match? #rx"phase-intx-fail: fail twin" p)) (op-twin-structure L4)))
    (check-true (let-values ([(ps n k) (eff-tokens-vs-op-elab E2)]) (ormap (lambda (p) (regexp-match? #rx"eff em01-pass: the hand token program" p)) ps))))
  ;; a vacuous corpus is red: a fail twin whose JSON kir-sig accepts, a site list missing one row
  (let* ([L (read-twins)] [cs (cdr (assq 'cases L))]
         [L2 (cons (cons 'cases (map (lambda (c) (if (eq? (car c) 'lit-i8-hi-fail) (list-set c 6 '(out "small" 127)) c)) cs)) (cdr L))]
         [L3 (map (lambda (e) (if (eq? (car e) 'dispositions) (cons 'dispositions (cddr e)) e)) L)])
    (check-true (ormap (lambda (p) (regexp-match? #rx"lit-i8-hi-fail: fail twin" p)) (kir-twin-structure L2)))
    (check-true (ormap (lambda (p) (regexp-match? #rx"do not equal kir-sig.rkt's rejection sites" p)) (kir-twin-structure L3))))
  ;; K11 deviation targets: counted as forms in the op as written (G2S-11 review)
  (define (k11 txt) (deviation-target-counts (read-shen-forms (string->bytes/utf-8 txt))))
  (check-equal? (k11 "(op o (body (f (catches throwable)) \\\\ (catches throwable)\n (g [h (catches throwable)])))
(deviation d (of o) (replace (catches throwable) (catches sql)) (replace (f (catches throwable)) (k)) (replace (zz) (k)))")
                '((d 1 2) (d 2 1) (d 3 0)))
  (check-equal? (k11 "(deviation d (of missing) (replace (x) (y)))") '((d 1 0)))
  ;; the shipped example: every replace target of every deviation occurs once in its op
  (for ([m (deviation-target-counts (call-with-input-file (R "specs" "c7-shaped.g2s.shen") read-shen-forms))])
    (check-equal? (caddr m) 1 (format "~a replace #~a" (car m) (cadr m)))))
