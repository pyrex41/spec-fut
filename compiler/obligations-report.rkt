#lang racket/base
;; The evidence/obligations.json content (G1-10; moved out of kir-tv.rkt at G2-04).
;; Untrusted: evidence formatting only. Nothing reads it back for soundness; the
;; checks it reports (TV1, TV2 and the erased-obligation manifest) are done by
;; kir-tv.rkt before this runs, and compiler.rkt writes it. Its content is pinned
;; by compiler/test-fixtures/tv-test.rkt (shipped specs) and by kir-tv.rkt's tests.
;;
;; No timing; deterministic for a given live set. rows: the spec's transition rows
;; (ids are row indices). manifest: kir-verify's discharged (transition-name rule
;; source-string). erased: the partial evaluator's (clause-id rule source-string).
;; tv: the translation-validation summary translation-validate returns.
;; maps (G2-17): the erased spec's `maps` (field, leaves, cap, strategy,
;; assumption), empty for a spec without bounded maps. Every array-index
;; obligation on a map's leaves (a slot read or write; the insert's write at slot
;; N is the capacity obligation, kir-rules full-slot) is proved for that map's N
;; slots only: its entry gains `bound`, the map, N, the strategy and the
;; assumption, labelled bounded (G2-DESIGN §2.6). Without maps nothing changes.
(require racket/list (only-in "kir-sig.rkt" sig-row-name sig-field-name int64-max)
         (only-in "kir-contracts.rkt" sig-conserved))
(provide obligations-report)

(define (obligations-report s rows live manifest erased tv #:maps [maps '()])
  (define names (for/list ([row rows]) (sig-row-name s row)))
  (define erased-named
    (remove-duplicates (for/list ([e erased]) (list (list-ref names (first e)) (second e) (third e)))))
  (define conserved (sig-conserved s))
  (define (entry m)
    (define h (hasheq 'rule (second m) 'expr (third m)))
    (define bound (and (equal? (second m) "array-index") (map-bound maps (third m))))
    (cond [(and conserved (equal? (second m) "inductive-supply"))
           (hash-set h 'assumes (format "sum(~a) <= ~a before the step" (sig-field-name conserved) int64-max))]
          [bound (hash-set h 'bound bound)]
          [else h]))
  (hasheq 'transitions
          (for/list ([name names] [id (in-naturals)])
            (define mine (remove-duplicates (filter (lambda (m) (equal? (first m) name)) manifest)))
            (hasheq 'id id 'name name 'live (and (memv id live) #t)
                    'discharged (length mine)
                    'erased (for/list ([m erased-named] #:when (equal? (first m) name)) (entry m))
                    'eliminated (for/list ([m mine] #:unless (member m erased-named)) (entry m))))
          'pruned (for/list ([name names] [id (in-naturals)] #:unless (memv id live))
                    (hasheq 'id id 'name name))
          'translation_validation tv))

;; The map whose leaf an array-index obligation's source (get/set leaf ...) names.
(define (map-bound maps src)
  (define e (with-handlers ([exn:fail? (lambda (_) #f)])
              (parameterize ([read-accept-reader #f] [read-accept-lang #f]) (read (open-input-string src)))))
  (define leaf (and (list? e) (>= (length e) 3) (member (car e) '("get" "set")) (cadr e)))
  (for/first ([m maps] #:when (member leaf (hash-ref m 'leaves)))
    (hasheq 'map (hash-ref m 'field) 'N (hash-ref m 'cap) 'strategy (hash-ref m 'strategy)
            'assumption (hash-ref m 'assumption) 'label "bounded")))
