#lang racket
(require json)
(provide (struct-out exn:diagnostic) current-stage current-rule current-transition current-expr raise-diagnostic
         with-diagnostics run-cli)
(struct exn:diagnostic exn:fail (payload) #:transparent)
(define current-stage (make-parameter "core"))
(define current-rule (make-parameter "validate"))
(define current-transition (make-parameter 'null))
(define current-expr (make-parameter 'null))
(define deliver (make-parameter raise))
(define (raise-diagnostic reason [model (hash)])
  ((deliver) (exn:diagnostic reason (current-continuation-marks)
                         (hasheq 'ok #f 'stage (current-stage) 'rule (current-rule)
                                 'transition (current-transition) 'expr (current-expr)
                                 'reason reason 'model model))))
(define-syntax-rule (with-diagnostics stage rule expr body ...)
  (parameterize ([current-stage stage] [current-rule rule] [current-expr expr])
    (with-handlers ([exn:diagnostic? raise]
                    [exn:fail? (lambda (e) (raise-diagnostic (exn-message e)))])
      body ...)))
(define (run-cli stage f)
  (define args (vector->list (current-command-line-arguments)))
  (define json? (member "--json" args))
  (parameterize ([current-command-line-arguments (list->vector (remove "--json" args))])
    (with-handlers ([exn:diagnostic?
                     (lambda (e)
                       (if json? (write-json (exn:diagnostic-payload e) (current-error-port))
                           (eprintf "~a" (exn-message e)))
                       (newline (current-error-port)) (exit 1))])
      ;; Carry the original diagnostic across Rosette's exception-to-VC boundary.
      (define failure
        (let/ec report
          (parameterize ([deliver report]) (with-diagnostics stage "input" 'null (f)))
          #f))
      (when failure (raise failure))
      (when json? (write-json (hasheq 'ok #t)) (newline)))))
