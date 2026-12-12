#lang racket
(require "supercompile.rkt")
(provide emit)
(define (render e target)
  (define (r x) (render x target))
  (define c? (eq? target 'c))
  (match e
    ['x (if c? "x" "X")] ['s (if c? "s" "S")]
    [(? boolean?) (if c? (if e "1" "0") (if e "true" "false"))]
    [(? integer?) (if (and c? (= e (- (expt 2 63)))) "INT64_MIN" (~a e))]
    [(list 'if b t f)
     (format (if c? "(~a ? ~a : ~a)" "(case ~a of true -> ~a; false -> ~a end)")
             (r b) (r t) (r f))]
    [(list op a b)
     (format "(~a ~a ~a)" (r a)
             (case op [(=) (if c? "==" "=:=")] [(<=) (if c? "<=" "=<")] [else op])
             (r b))]))

(define (c-body tree)
  (match tree
    ['reject "return (Result){0,s,k};"]
    [(list 'branch g t f)
     (format "if (~a) { ~a } else { ~a }" (render g 'c) (c-body t) (c-body f))]
    [(list 'recur v effects ...)
     (string-append
      (apply string-append
             (for/list ([e effects])
               (format "if (k==cap) {return (Result){-1,s,k};} log[k++]=~a;\n" (render e 'c))))
      (if (eq? v (quote s)) "continue;" (format "s=~a; continue;" (render v (quote c)))))]))
(define (erl-body tree)
  (match tree
    ['reject "{false,S,lists:reverse(Log)}"]
    [(list 'branch g t f)
     (format "case ~a of true -> ~a; false -> ~a end" (render g 'erl) (erl-body t) (erl-body f))]
    [(list 'recur v effects ...)
     (format "loop(T,~a,~a)" (render v 'erl)
             (for/fold ([acc "Log"]) ([e effects]) (format "[~a|~a]" (render e 'erl) acc)))]))

(define (emit a dir)
  (define p (artifact-source a))
  (define tree (validate p (artifact-residual a)))
  (define fields (program-fields p))
  (make-directory* dir)
  (define (write-out file text)
    (display-to-file text (build-path dir file) #:exists 'replace))
  (write-out "graph.rktd" (pretty-format (artifact-graph a)))
  (write-out "residual.rktd" (pretty-format tree))
  (write-out "proof.rktd" (pretty-format (list 'nil 'identity 'cons 'state-invariant 'equal-step 'ordered-effects fields)))
  (write-out "process.c"
    (string-append
     "#include <stdint.h>\n#include <stddef.h>\ntypedef struct { int ok; int64_t state; size_t count; } Result;\n"
     "Result process(const int64_t *xs,size_t n,int64_t s,const int64_t *cfg,size_t m,int64_t *log,size_t cap){\n"
     "(void)cfg;(void)log;(void)cap;size_t k=0;\n"
     (format "if (s<0 || m!=~a~a) return (Result){-2,s,0};\n" (length fields)
             (apply string-append (for/list ([v fields] [i (in-naturals)])
                                    (format " || cfg[~a]!=~a" i (render v 'c)))))
     "for(size_t i=0;i<n;i++){int64_t x=xs[i]; if(x<0)return (Result){-2,s,k};\n"
     (c-body tree) "\n} return (Result){1,s,k};}\n"))
  (write-out "ledger_process.erl"
    (format "-module(ledger_process).\n-export([run/3]).\nrun(Xs,S,~a) when is_integer(S), S>=0, S=<9223372036854775807 -> loop(Xs,S,[]);\nrun(_,_,_) -> fallback.\nloop([],S,Log) -> {true,S,lists:reverse(Log)};\nloop([X|T],S,Log) when is_integer(X), X>=0, X=<9223372036854775807 -> _=T, ~a;\nloop(_,_,_)->fallback.\n"
            (string-append "[" (string-join (map ~a fields) ",") "]") (erl-body tree))))

(module+ main
  (match-define (list input output) (vector->list (current-command-line-arguments)))
  (define p
    (parameterize ([read-accept-reader #f] [read-accept-graph #f])
      (apply program (call-with-input-file input read))))
  (define-values (results cpu elapsed gc) (time-apply specialize (list p)))
  (define a (first results))
  (unless (artifact-residual a) (error 'compile "use interpreter: ~s" (artifact-graph a)))
  (printf "drive + validation: ~a ms CPU, ~a ms elapsed\n" cpu elapsed)
  (printf "proof replay: ")
  (time (void (validate p (artifact-residual a))))
  (emit a output))
