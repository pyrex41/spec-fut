#lang rosette
(provide fresh-vc)
;; Preserve the caller's VC and propagate exceptions captured by with-vc.
(define-syntax-rule (fresh-vc body)
  (let ([result (with-vc vc-true body)])
    (if (failed? result) (raise (result-value result)) (result-value result))))
