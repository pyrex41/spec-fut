#lang rosette
;; Value domains for the Q-IR interpreter (G2-05; G2-DESIGN §3.2, Critic C8).
;; Trusted. q-interp.rkt is parametric in (fixpoint, key_c, le_c, contains_c,
;; dedupe); this module instantiates the five parameters twice, mirroring
;; kir-dom.rkt over kir-interp.rkt:
;;
;;  Q-sym   (make-Q-sym depth)  Rosette terms; text is an integer encoding.
;;          fixpoint    unrolls the recursion `depth` times (linear steps by
;;                      delta, non-linear by re-deduped union); the bound is an
;;                      obligation assumption, labelled bounded;
;;          key_c       integer `=` (text, int) and `<=>` (bool);
;;          le_c        integer `<=`;
;;          dedupe      every row position kept, multiplicity 1 for the first
;;                      live occurrence of a tuple (under key_c) and 0 after.
;;  Q-conc  concrete host values; text cells are strings.
;;          fixpoint    iterates acc := dedupe(acc ++ step(acc)) from
;;                      dedupe(base) until no row is added (Q-IR has no negation
;;                      or difference, so the step is monotone and this is the
;;                      least fixpoint on a finite database);
;;          key_c       `equal?` (exact, binary; collation keys from G2-22);
;;          le_c        integer `<=`;
;;          dedupe      the first live occurrence of each tuple (under key_c),
;;                      multiplicity 1; later and dead rows dropped.
;;  contains_c is unused before G2-26 in both domains (the slot fails if called).
;;
;; run-q-conc is the concrete entry point of the differentials: a database of
;; plain tuples (a table absent from the hash is empty) in, the result bag out,
;; each tuple repeated by its multiplicity, in row order.
(require racket/list "q-schema.rkt" "q-interp.rkt")
(provide make-Q-sym Q-conc run-q-conc)

(define (no-contains . _)
  (error 'q-dom "contains is not a Q-IR operator before G2-26"))

(define (int-le a b _type) (<= a b))

;; ---- Q-sym ----------------------------------------------------------------

(define (sym-key= a b type)
  (if (eq? type 'bool) (<=> a b) (= a b)))

(define (sym-dedupe rows types)
  (for/list ([ri rows] [i (in-naturals)])
    (define ti (krow-tuple ri))
    (define mi (krow-mult ri))
    (define seen?
      (for/fold ([acc #f]) ([j (in-range i)])
        (define rj (list-ref rows j))
        (|| acc (&& (> (krow-mult rj) 0)
                    (tuple-key=? sym-key= (krow-tuple rj) ti types)))))
    (krow ti (if (&& (> mi 0) (! seen?)) 1 0))))

(define ((sym-fixpoint depth) linear? base step dedupe)
  (if linear?
      (let loop ([k 0] [delta base] [acc base])
        (if (>= k depth)
            acc
            (let ([next-delta (step delta)])
              (loop (add1 k) next-delta (append acc next-delta)))))
      (let loop ([k 0] [acc (dedupe base)])
        (if (>= k depth)
            acc
            (loop (add1 k) (dedupe (append base (step acc))))))))

(define (make-Q-sym depth)
  (qdom (sym-fixpoint depth) sym-key= int-le no-contains sym-dedupe))

;; ---- Q-conc ---------------------------------------------------------------

(define (conc-key= a b _type) (equal? a b))

(define (conc-dedupe rows types)
  (reverse
   (for/fold ([out '()]) ([r rows] #:when (> (krow-mult r) 0))
     (if (for/or ([o out]) (tuple-key=? conc-key= (krow-tuple o) (krow-tuple r) types))
         out
         (cons (krow (krow-tuple r) 1) out)))))

(define (conc-fixpoint _linear? base step dedupe)
  (let loop ([acc (dedupe base)])
    (define next (dedupe (append acc (step acc))))
    (if (= (length next) (length acc))
        acc
        (loop next))))

(define Q-conc (qdom conc-fixpoint conc-key= int-le no-contains conc-dedupe))

(define (run-q-conc q db schema params-map)
  (define kdb
    (for/hash ([t (q-schema-tables schema)])
      (values (q-table-name t)
              (for/list ([tup (hash-ref db (q-table-name t) '())]) (krow tup 1)))))
  (append*
   (for/list ([r (q-interp Q-conc q kdb schema params-map)])
     (make-list (krow-mult r) (krow-tuple r)))))

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (define db
    (hash "accounts"
          (list (list 1 10 100 0 "a@t1.test")
                (list 2 10 250 1 "b@t1.test")
                (list 3 10 100 0 "a@t1.test")
                (list 4 20 999 0 "d@t2.test"))))

  ;; 1. Q-conc: bag semantics, row order kept, DISTINCT keeps first occurrences.
  (check-equal? (run-q-conc '(project ("balance" "owner_email") (scan "accounts")) db s (hash))
                '((100 "a@t1.test") (250 "b@t1.test") (100 "a@t1.test") (999 "d@t2.test")))
  (check-equal? (run-q-conc '(distinct (project ("balance" "owner_email") (scan "accounts"))) db s (hash))
                '((100 "a@t1.test") (250 "b@t1.test") (999 "d@t2.test")))
  ;; 2. Q-conc key_c compares text exactly (strings, not an integer encoding).
  (check-equal? (run-q-conc '(filter (= "owner_email" (param "e" "text")) (scan "accounts"))
                            db s (hash "e" "a@t1.test"))
                '((1 10 100 0 "a@t1.test") (3 10 100 0 "a@t1.test")))
  ;; 3. le_c orders < <= > >= in both directions.
  (for ([op '(< <= > >=)] [want '((1 3) (1 2 3) (4) (2 4))])
    (check-equal? (map car (run-q-conc `(filter (,op "balance" 250) (scan "accounts")) db s (hash)))
                  want))
  ;; 4. A table absent from the database hash is empty.
  (check-equal? (run-q-conc '(scan "transfers") db s (hash)) '())
  ;; 5. Q-conc fixpoint converges on a cycle (1 -> 2 -> 3 -> 1).
  (define edges (hash "org_edges" '((10 1 2) (10 2 3) (10 3 1))))
  (define reach
    '(fixpoint "reach"
       (project ("parent_org" "child_org") (scan "org_edges"))
       (project ("parent_org" "r_child_org")
         (filter (= "child_org" "r_parent_org")
           (join (scan "reach") (project ("parent_org" "child_org") (scan "org_edges")) #t)))))
  (check-equal? (length (run-q-conc reach edges s (hash))) 9)
  ;; 6. The contains_c slot is not an operator yet.
  (check-exn #rx"before G2-26" (lambda () ((qdom-contains Q-conc) "a" "b")))
  ;; 7. Q-sym and Q-conc dedupe agree on a concrete bag.
  (define rows (list (krow '(1) 1) (krow '(2) 0) (krow '(1) 2) (krow '(3) 1)))
  (check-equal? (map krow-tuple (filter (lambda (r) (> (krow-mult r) 0))
                                        ((qdom-dedupe (make-Q-sym 3)) rows '(int))))
                (map krow-tuple ((qdom-dedupe Q-conc) rows '(int)))))
