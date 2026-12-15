#lang racket/base
;; L1, the K-IR side (G2S-05b step A; INTEGRATION §6.2 row L1; RATIFY.md "Orchestrator ruling:
;; G2S-05's L1 leg (2026-12-15)"). tcb-report class: untrusted (a harness: compiler/lang/g2s-kx.rkt
;; --suite l1 compares its output byte for byte with sir-eval's, lang/shen/sir-eval/machine.shen).
;;
;; From a typed K-IR spec (the JSON spelling of the L1 fixture, checks/mutant-build.rkt shape-spec
;; typed-rp) and a seed it writes, into OUT:
;;   l1-input       the typed frames for sir-eval, one per line: every state cell, the selector, every
;;                  input, as typed tokens (below)
;;   kir-out        k-step D-conc over the elaborated spec (checked-ledger) on each frame's words, the
;;                  words made by THIS file's encoder (independent of the elaborator), the output
;;                  words decoded with the elaborator's dec (kir-rules lay-dec) and printed as tokens
;;   kir-elab-out   the same, the input words made by the elaborator's own enc (lay-enc): the control
;;                  leg. An elaborator that is consistent with itself but not with the declaration
;;                  (EL-2: enum codes in string order) leaves it equal to sir-eval and turns kir-out red
;; and prints "L1-KSTEP frames=N tag=K:count ..." (the rows each frame took).
;;
;; Typed values and tokens (the same on both sides): an int, date or timestamp is its word in decimal
;; (a date's day number, a timestamp's microseconds, as the codec's literal decoding gives them); an
;; enum is its label; an option is `none` or `some` then the payload's tokens; a record is its fields'
;; tokens in declaration order. A selector of an enum_open type is a label, or a decimal code outside
;; the labels (the reject path). Output line: every state cell, the tag (decimal), every output field,
;; then every request slot (m per port op that declares max_per_step).
;;
;; The encoder (G2-DESIGN §2.2, the declared erasure): int, date, timestamp -> the word; enum -> the
;; codec's declaration index (codec-ref decode-literal); option -> tag (0 none, 1 some) then the
;; payload's words, canonical (all-minimum) when none; record -> the fields' words in declaration
;; order. A field's leaves are field-major, each leaf an array over the cells. Dates and timestamps
;; are drawn as literals and decoded by the codec. Values are drawn inside domain and wf_T, with the
;; bounds favoured, and a fixed list of boundary frames comes first (hold 500 / 501 / none on peek,
;; seen equal and unequal, extra none, every mode on reset, selectors outside the labels).
;;
;;   racket compiler/lang/l1-kstep.rkt SPEC.json OUT SEED N
(require racket/list racket/string racket/match racket/file json
         (only-in "../compiler.rkt" checked-ledger elaborate-spec)
         (only-in "../kir-sig.rkt" parse-signature sig-fields sig-field-len sig-inputs)
         (only-in "../kir-interp.rkt" k-step k-env k-valid-state)
         (only-in "../kir-dom.rkt" D-conc)
         (only-in "../kir-rules.rkt" type-layout lay-dec lay-enc lay-words some some? some-v)
         (only-in "../codec-ref.rkt" decode-literal))
(provide l1-run)

;; ---- the declared types (the spec's `types`, read directly) ------------------------------
(define (resolve types t)
  (if (string? t) (resolve types (hash-ref types (string->symbol t) (lambda () (error 'l1 "unknown type ~a" t)))) t))
(define (kind u)
  (for/first ([k '(int enum enum_open record option date datetime timestamp newtype)] #:when (hash-has-key? u k)) k))
(define (int-range u)
  (define b (hash-ref u 'int))
  (define bits (hash-ref b 'bits))
  (define signed? (hash-ref b 'signed))
  (values (hash-ref u 'min (if signed? (- (expt 2 (sub1 bits))) 0))
          (hash-ref u 'max (min (sub1 (expt 2 63)) (sub1 (expt 2 (if signed? (sub1 bits) bits)))))))
(define (labels u) (map car (hash-ref u 'enum)))
(define date-lo-lit "1000-01-01")
(define date-hi-lit "9999-12-31")
(define ts-lo-lit "1970-01-01 00:00:01")
(define ts-hi-lit "2038-01-19 03:14:07")

;; ---- independent encoder ------------------------------------------------------------------
(define (enc types t v)
  (define u (resolve types t))
  (case (kind u)
    [(int date datetime timestamp) (list v)]
    [(newtype) (enc types (hash-ref u 'of) v)]
    [(enum) (list (decode-literal (cons 'enum (labels u)) v))]
    [(option) (match v ['none (cons 0 (canon types (hash-ref u 'option)))]
                [(list 'some x) (cons 1 (enc types (hash-ref u 'option) x))])]
    [(record) (append* (for/list ([f (hash-ref u 'record)] [x v]) (enc types (second f) x)))]
    [else (error 'l1 "no encoding for ~s" u)]))
(define (canon types t)
  (define u (resolve types t))
  (case (kind u)
    [(int) (let-values ([(lo hi) (int-range u)]) (list lo))]
    [(newtype) (canon types (hash-ref u 'of))]
    [(enum) '(0)]
    [(date) (list (decode-literal 'date date-lo-lit))]
    [(timestamp) (list (decode-literal (list 'timestamp (hash-ref (hash-ref u 'timestamp) 'fsp)) ts-lo-lit))]
    [(option) (cons 0 (canon types (hash-ref u 'option)))]
    [(record) (append* (for/list ([f (hash-ref u 'record)]) (canon types (second f))))]
    [else (error 'l1 "no canonical value for ~s" u)]))

;; ---- tokens ---------------------------------------------------------------------------------
(define (toks types t v)
  (define u (resolve types t))
  (case (kind u)
    [(int date datetime timestamp) (list (number->string v))]
    [(newtype) (toks types (hash-ref u 'of) v)]
    [(enum) (list v)]
    [(enum_open) (list (if (string? v) v (number->string v)))]
    [(option) (match v ['none '("none")] [(list 'some x) (cons "some" (toks types (hash-ref u 'option) x))])]
    [(record) (append* (for/list ([f (hash-ref u 'record)] [x v]) (toks types (second f) x)))]
    [else (error 'l1 "no tokens for ~s" u)]))
;; kir-rules values (lay-dec) <-> this file's
(define (from-kr types t v)
  (define u (resolve types t))
  (case (kind u)
    [(option) (if (some? v) (list 'some (from-kr types (hash-ref u 'option) (some-v v))) 'none)]
    [(record) (for/list ([f (hash-ref u 'record)] [x v]) (from-kr types (second f) x))]
    [(newtype) (from-kr types (hash-ref u 'of) v)]
    [else v]))
(define (to-kr types t v)
  (define u (resolve types t))
  (case (kind u)
    [(option) (match v ['none 'none] [(list 'some x) (some (to-kr types (hash-ref u 'option) x))])]
    [(record) (for/list ([f (hash-ref u 'record)] [x v]) (to-kr types (second f) x))]
    [(newtype) (to-kr types (hash-ref u 'of) v)]
    [else v]))

;; ---- seeded values inside domain and wf_T ----------------------------------------------------
(define (pick lo hi)
  (match (random 6)
    [0 lo] [1 hi] [2 (min hi (+ lo 1))] [3 (max lo (- hi 1))]
    [_ (+ lo (random (add1 (min 1000 (- hi lo)))))]))
(define (two n) (if (< n 10) (format "0~a" n) (number->string n)))
(define (date-lit)
  (match (random 5)
    [0 date-lo-lit] [1 date-hi-lit]
    [_ (format "~a-~a-~a" (+ 1000 (random 9000)) (two (add1 (random 12))) (two (add1 (random 28))))]))
(define (ts-lit)
  (match (random 5)
    [0 ts-lo-lit] [1 ts-hi-lit]
    [_ (format "~a-~a-~a ~a:~a:~a" (+ 1971 (random 66)) (two (add1 (random 12))) (two (add1 (random 28)))
               (two (random 24)) (two (random 60)) (two (random 60)))]))
(define (draw types t)
  (define u (resolve types t))
  (case (kind u)
    [(int) (let-values ([(lo hi) (int-range u)]) (pick lo hi))]
    [(newtype) (draw types (hash-ref u 'of))]
    [(enum) (list-ref (labels u) (random (length (labels u))))]
    [(date) (decode-literal 'date (date-lit))]
    [(timestamp) (decode-literal (list 'timestamp (hash-ref (hash-ref u 'timestamp) 'fsp)) (ts-lit))]
    [(option) (if (zero? (random 3)) 'none (list 'some (draw types (hash-ref u 'option))))]
    [(record) (for/list ([f (hash-ref u 'record)]) (draw types (second f)))]
    [else (error 'l1 "cannot draw ~s" u)]))

;; ---- the fixture's frames ---------------------------------------------------------------------
;; frame: (state sel inputs), state a list per field of its cells
(struct frame (state sel inputs) #:transparent)
(define (l1-frames spec seed n)
  (define types (hash-ref spec 'types))
  (define sg (hash-ref spec 'signature))
  (define fields (hash-ref sg 'state))
  (define ops (hash-ref (resolve types (hash-ref (hash-ref sg 'selector) 'type)) 'enum_open))
  (define (rand-frame)
    (frame (for/list ([f fields]) (for/list ([_ (in-range (hash-ref f 'len))]) (draw types (hash-ref f 'type))))
           (match (random 10) [0 (list-ref '(-1 2 3 -9) (random 4))] [k (list-ref ops (modulo k (length ops)))])
           (for/list ([p (hash-ref sg 'input)]) (draw types (hash-ref p 'type)))))
  (random-seed seed)
  ;; boundaries (G2S-05b: hold=500 on peek): edits of a drawn frame, by field and input name
  (define (fi name) (index-where fields (lambda (f) (equal? (hash-ref f 'name) name))))
  (define (pi name) (index-where (hash-ref sg 'input) (lambda (p) (equal? (hash-ref p 'name) name))))
  (define (set-cell fr name i v) (struct-copy frame fr [state (list-update (frame-state fr) (fi name) (lambda (cs) (list-set cs i v)))]))
  (define (set-in fr name v) (struct-copy frame fr [inputs (list-set (frame-inputs fr) (pi name) v)]))
  (define (peek-ok hold)                       ; idx 1, seen differs, extra some, slots[1].hold = hold
    (let* ([fr (struct-copy frame (rand-frame) [sel "peek"])]
           [fr (set-in fr "idx" 1)]
           [fr (set-cell fr "seen" 0 'none)]
           [fr (set-cell fr "seen" 1 (list 'some (decode-literal 'date "2026-12-15")))]
           [fr (set-cell fr "extra" 1 (list 'some (list 1000 "done")))])
      (set-cell fr "slots" 1 (list "busy" 0 hold))))
  (define boundary
    (append
     (list (peek-ok '(some 500)) (peek-ok '(some 501)) (peek-ok 'none) (peek-ok '(some 0)) (peek-ok '(some 1000))
           (set-cell (peek-ok '(some 1)) "seen" 0 (list 'some (decode-literal 'date "2026-12-15")))   ; seen equal
           (set-cell (peek-ok '(some 1)) "seen" 1 'none)                                               ; none/none
           (set-cell (peek-ok '(some 1)) "extra" 1 'none)                                              ; extra none
           (set-in (peek-ok '(some 1)) "idx" 0))                                                       ; idx 0
     (for*/list ([m '("idle" "busy" "done")] [i '(0 1)])
       (let* ([fr (struct-copy frame (rand-frame) [sel "reset"])] [fr (set-in fr "idx" i)])
         (set-cell fr "slots" i (list m 1000 '(some 1000)))))
     (for/list ([s '(-1 2)]) (struct-copy frame (rand-frame) [sel s]))))
  (append boundary (for/list ([_ (in-range n)]) (rand-frame))))

;; ---- the run ------------------------------------------------------------------------------------
(define (l1-run spec-file out seed n)
  (define spec (call-with-input-file spec-file read-json))
  (define types (hash-ref spec 'types))
  (define sg (hash-ref spec 'signature))
  (define fields (hash-ref sg 'state))
  (define s (parse-signature (elaborate-spec spec)))
  (define clauses (checked-ledger spec))
  (define ops (hash-ref (resolve types (hash-ref (hash-ref sg 'selector) 'type)) 'enum_open))
  (define outs (hash-ref (hash-ref sg 'output) 'fields '()))
  (define slot-ops (for*/list ([p (hash-ref (hash-ref sg 'effects (hasheq)) 'ports '())] [o (hash-ref p 'ops)] #:when (hash-ref o 'max_per_step #f))
                     (cons (hash-ref o 'in) (hash-ref o 'max_per_step))))
  (define (lay t) (type-layout types t))
  (define (nw t) (length (lay-words (lay t))))
  (unless (= (length (sig-fields s)) (for/sum ([f fields]) (nw (hash-ref f 'type))))
    (error 'l1 "the elaborated sig has ~a state fields, the declared leaves ~a" (length (sig-fields s)) (for/sum ([f fields]) (nw (hash-ref f 'type)))))
  (define frames (l1-frames spec seed n))
  ;; words of a frame: per field, its cells' words transposed into one array per leaf
  (define (state-words fr encode)
    (append* (for/list ([f fields] [cells (frame-state fr)])
               (define ws (for/list ([c cells]) (encode (hash-ref f 'type) c)))
               (for/list ([k (in-range (nw (hash-ref f 'type)))]) (map (lambda (w) (list-ref w k)) ws)))))
  (define (sel-word v) (if (string? v) (decode-literal (cons 'enum ops) v) v))
  (define (input-words fr encode) (append* (for/list ([p (hash-ref sg 'input)] [v (frame-inputs fr)]) (encode (hash-ref p 'type) v))))
  (define (mine t v) (enc types t v))
  (define (elab t v) ((lay-enc (lay t)) (to-kr types t v)))
  (define (run fr encode)
    (define env (k-env s (state-words fr encode) (sel-word (frame-sel fr)) (input-words fr encode)))
    (unless (k-valid-state D-conc s env) (error 'l1 "frame outside wf_T: ~s" fr))
    (define r (k-step D-conc s clauses env))
    (define-values (cells tail) (split-at r (length (sig-fields s))))
    ;; decode: per field, its leaves' arrays back into cells, each through the elaborator's dec
    (define-values (state-toks _rest)
      (for/fold ([acc '()] [cs cells]) ([f fields])
        (define t (hash-ref f 'type))
        (define-values (mine-cs rest) (split-at cs (nw t)))
        (values (append acc (for/list ([i (in-range (hash-ref f 'len))])
                              (toks types t (from-kr types t ((lay-dec (lay t)) (map (lambda (leaf) (list-ref leaf i)) mine-cs))))))
                rest)))
    (define-values (tail-toks rest)
      (for/fold ([acc '()] [ws (cdr tail)])
                ([t (append (map (lambda (o) (hash-ref o 'type)) outs)
                            (append* (for/list ([so slot-ops]) (make-list (cdr so) (hasheq 'option (car so))))))])
        (define-values (w rest) (split-at ws (nw t)))
        (values (append acc (list (toks types t (from-kr types t ((lay-dec (lay t)) w))))) rest)))
    (unless (null? rest) (error 'l1 "~a output words left over" (length rest)))
    (values (car tail) (string-join (append* (append state-toks (list (list (number->string (car tail)))) tail-toks)) " ")))
  (make-directory* out)
  (define tags (make-hash))
  (define (write-file name f) (call-with-output-file (build-path out name) #:exists 'truncate (lambda (o) (for ([fr frames]) (fprintf o "~a\n" (f fr))))))
  (write-file "l1-input" (lambda (fr) (string-join (append (append* (for/list ([f fields] [cs (frame-state fr)]) (append* (for/list ([c cs]) (toks types (hash-ref f 'type) c)))))
                                                            (toks types (hash-ref (hash-ref sg 'selector) 'type) (frame-sel fr))
                                                            (append* (for/list ([p (hash-ref sg 'input)] [v (frame-inputs fr)]) (toks types (hash-ref p 'type) v))))
                                                    " ")))
  (write-file "kir-out" (lambda (fr) (let-values ([(tag line) (run fr mine)]) (hash-update! tags tag add1 0) line)))
  (write-file "kir-elab-out" (lambda (fr) (let-values ([(tag line) (run fr elab)]) line)))
  (printf "L1-KSTEP frames=~a seed=~a ~a\n" (length frames) seed
          (string-join (for/list ([k (sort (hash-keys tags) <)]) (format "tag=~a:~a" k (hash-ref tags k))) " ")))

(module+ main
  (match-define (vector spec out seed n) (current-command-line-arguments))
  (l1-run spec out (string->number seed) (string->number n)))
