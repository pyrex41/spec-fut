#lang racket/base
;; L0 leg (b) (G2S-05; G2S-DAG row G2S-05, control EL-1): k-step under D-conc over dsl-read's typed
;; core of a machine of a g2s module, on an existing frame corpus. tcb-report class: untrusted (a
;; harness: its output is compared byte for byte with the golden-pinned oracle-expected by
;; compiler/lang/g2s-kx.rkt --suite l0, and with sir-eval's). The clauses come from checked-ledger
;; (kir-verify over the elaborated spec), exactly as checks/oracle.rkt gets them from the JSON spec;
;; frames are read as decimal integers and printed as oracle.rkt prints them.
;;
;;   racket compiler/lang/l0-kstep.rkt MODULE.g2s.shen MACHINE INPUT OUTPUT
(require racket/list racket/string racket/match "dsl-read.rkt"
         (only-in "../compiler.rkt" checked-ledger elaborate-spec)
         (only-in "../kir-sig.rkt" parse-signature sig-fields sig-field-len sig-inputs)
         (only-in "../kir-interp.rkt" k-step k-env)
         (only-in "../kir-dom.rkt" D-conc))
(provide machine-spec)

;; the typed core of MACHINE as a K-IR JSON spec
(define (machine-spec path machine)
  (define mc (sir-core-machines (dsl-core (dsl-read-file path))))
  (cdr (or (assq machine mc) (error 'l0-kstep "no machine ~a in ~a" machine path))))

(module+ main
  (match-define (vector src machine in out) (current-command-line-arguments))
  (define spec (machine-spec src (string->symbol machine)))
  (define s (parse-signature (elaborate-spec spec)))
  (define clauses (checked-ledger spec))
  (define lens (map sig-field-len (sig-fields s)))
  (define n-in (length (sig-inputs s)))
  (call-with-output-file out #:exists 'truncate
    (lambda (o)
      (for ([line (in-lines (open-input-file in))])
        (define ws (map string->number (string-split line " ")))
        (unless (and (andmap exact-integer? ws) (= (length ws) (+ (apply + lens) 1 n-in)))
          (error 'l0-kstep "bad frame ~s" line))
        (define-values (fields rest)
          (for/fold ([acc '()] [r ws] #:result (values (reverse acc) r)) ([n lens])
            (values (cons (take r n) acc) (drop r n))))
        (define next (k-step D-conc s clauses (k-env s fields (car rest) (cdr rest))))
        (fprintf o "~a\n" (string-join (map number->string (flatten next)) " "))))))
