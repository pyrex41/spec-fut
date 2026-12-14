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
;;          key_c       integer `=` (text, int) and `<=>` (bool); at a collated
;;                      text type text:<c> (G2-22b′), `=` of an uninterpreted
;;                      key function key_c : int -> int, one per collation per
;;                      domain instance (so not injective: a proof holds for
;;                      every key function, the concrete one included);
;;          le_c        integer `<=` (at plain text: on the encoding, which a
;;                      proof leaves free, so it covers code point order); G2-24′:
;;                      at a collated type `<=` of its key function, at an
;;                      enum type `<=` of the declaration index (its encoding);
;;          dedupe      every row position kept, multiplicity 1 for the first
;;                      live occurrence of a tuple (under key_c) and 0 after;
;;                      the kept row shows q-interp's class-rep (G2-22b′).
;;  Q-conc  concrete host values; text cells are strings.
;;          fixpoint    iterates acc := dedupe(acc ++ step(acc)) from
;;                      dedupe(base) until acc no longer changes (a class's
;;                      representative can shrink with no row added) (Q-IR has no negation
;;                      or difference, so the step is monotone and this is the
;;                      least fixpoint on a finite database);
;;          key_c       `equal?` (exact, binary); at a collated text type
;;                      text:<c> (G2-22b′), `equal?` of q-coll's coll-key under
;;                      c (q-coll fails closed outside the collation's domain);
;;          le_c        integer `<=`; at plain text, code point order (string<=?); G2-24′:
;;                      at a collated type q-coll's coll-le (pad-compare), at an enum
;;                      type the declaration index;
;;          dedupe      the first live occurrence of each tuple (under key_c),
;;                      multiplicity 1, showing q-interp's class-rep (G2-22b′:
;;                      per collated column the code point minimum over the
;;                      class); later and dead rows dropped.
;;  contains_c  (G2-26′; G2-DESIGN §3.8) the restricted LIKE, at the comparison's collation c:
;;          Q-sym   an uninterpreted function (int, int) -> bool per collation per domain instance,
;;                  with function congruence on the raw arguments only: NO key_c congruence (under
;;                  PAD key_c('abc') = key_c('abc ') while 'abc ' contains 'c ' and 'abc' does not);
;;          Q-conc  q-coll's coll-contains? (a window of per-character weights, no pad).
;;          q-interp makes contains(NULL, p) = U before the slot is called.
;;  G2-20: SQL NULL is 'null in both domains (a nullable Q-sym cell is the union
;;  (if is-null 'null v), built in q-core.rkt). key_c is never called on NULL:
;;  q-interp's tuple-key=? makes NULL equal to NULL only, and its comparisons are U
;;  on NULL. The Kleene connectives are q-interp's, shared by both domains.
;;
;; run-q-conc is the concrete entry point of the differentials: a database of
;; plain tuples (a table absent from the hash is empty) in, the result bag out,
;; each tuple repeated by its multiplicity, in row order.
(require racket/list "q-schema.rkt" "q-interp.rkt" (only-in "q-coll.rkt" coll-key coll-le coll-contains?))
(provide make-Q-sym Q-conc run-q-conc)

(define (int-le a b _type) (<= a b))

;; ---- Q-sym ----------------------------------------------------------------

(define (make-sym-key=)
  ;; one uninterpreted key function per collation, created on first use, shared by every
  ;; comparison and dedupe of this domain instance (one proof's spec and opt)
  (define keys (make-hasheq))
  (define (key-of c)
    (hash-ref! keys c (lambda () (define-symbolic* key_c (~> integer? integer?)) key_c)))
  (values
   (lambda (a b type)
     (define c (type-collation type))
     (cond [(eq? type 'bool) (<=> a b)]
           [c (= ((key-of c) a) ((key-of c) b))]
           [else (= a b)]))
   ;; G2-24′ le_c: at a collated type, <= of the same key (a total preorder consistent with key_c)
   (lambda (a b type)
     (define c (type-collation type))
     (if c (<= ((key-of c) a) ((key-of c) b)) (<= a b)))))

(define ((make-sym-dedupe sym-key=) rows types)
  (for/list ([ri rows] [i (in-naturals)])
    (define ti (krow-tuple ri))
    (define mi (krow-mult ri))
    (define seen?
      (for/fold ([acc #f]) ([j (in-range i)])
        (define rj (list-ref rows j))
        (|| acc (&& (> (krow-mult rj) 0)
                    (tuple-key=? sym-key= (krow-tuple rj) ti types)))))
    (krow (class-rep int-le sym-key= rows i types) (if (&& (> mi 0) (! seen?)) 1 0))))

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

(define (make-sym-contains)
  ;; one uninterpreted contains_c per collation, as make-sym-key= (no key_c congruence)
  (define fs (make-hasheq))
  (lambda (x p type)
    ((hash-ref! fs (type-collation type) (lambda () (define-symbolic* contains_c (~> integer? integer? boolean?)) contains_c))
     x p)))

(define (make-Q-sym depth)
  (define-values (key= le) (make-sym-key=))
  (qdom (sym-fixpoint depth) key= le (make-sym-contains) (make-sym-dedupe key=)))

;; ---- Q-conc ---------------------------------------------------------------

(define (conc-key= a b type)
  (define c (type-collation type))
  (if c (equal? (coll-key c a) (coll-key c b)) (equal? a b)))

(define (conc-le a b type)
  (define ls (type-enum-labels type))
  (cond [ls (<= (index-of ls a) (index-of ls b))]                  ; G2-24′ declaration order
        [(type-collation type) (coll-le (type-collation type) a b)] ; G2-24′ pad-compare (== __k order on no_ctl)
        [(string? a) (string<=? a b)]
        [else (<= a b)]))

(define (conc-dedupe rows types)
  (reverse
   (for/fold ([out '()]) ([r rows] [i (in-naturals)] #:when (> (krow-mult r) 0))
     (if (for/or ([o out]) (tuple-key=? conc-key= (krow-tuple o) (krow-tuple r) types))
         out
         (cons (krow (class-rep conc-le conc-key= rows i types) 1) out)))))

(define (conc-fixpoint _linear? base step dedupe)
  (let loop ([acc (dedupe base)])
    (define next (dedupe (append acc (step acc))))
    (if (equal? next acc)
        acc
        (loop next))))

(define (conc-contains x p type) (coll-contains? (type-collation type) x p))

(define Q-conc (qdom conc-fixpoint conc-key= conc-le conc-contains conc-dedupe))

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
  ;; 6. G2-26′ contains_c: Q-conc is coll-contains? at the type's collation (general_ci folds, no pad).
  (check-true ((qdom-contains Q-conc) "Fix gì-1" "GI" 'text:utf8mb3_general_ci))
  (check-false ((qdom-contains Q-conc) "Fix gì-1" "GI" 'text:utf8mb3_bin))
  (check-false ((qdom-contains Q-conc) "abc" "c " 'text:utf8mb3_general_ci))
  ;; contains(NULL, p) = U (A9): neither contains nor its negation keeps the NULL row
  (define-runtime-path qcoll6 "../checks/qcoll/schema.json")
  (define idb (hash "issues" '((1 10 "abc" 1) (2 10 null 2))))
  (define (cids p) (run-q-conc `(project ("id") (filter ,p (scan "issues"))) idb (load-q-schema qcoll6) (hash "c" "B")))
  (check-equal? (cids '(contains "name" (param "c" "text"))) '((1)))
  (check-equal? (cids '(not (contains "name" (param "c" "text")))) '())
  ;; 7. Q-sym and Q-conc dedupe agree on a concrete bag.
  (define rows (list (krow '(1) 1) (krow '(2) 0) (krow '(1) 2) (krow '(3) 1)))
  (check-equal? (map krow-tuple (filter (lambda (r) (> (krow-mult r) 0))
                                        ((qdom-dedupe (make-Q-sym 3)) rows '(int))))
                (map krow-tuple ((qdom-dedupe Q-conc) rows '(int))))

  ;; 8. G2-20 3VL under Q-conc (checks/qnull schema): NULL is 'null.
  (define-runtime-path qnull-path "../checks/qnull/schema.json")
  (define ns (load-q-schema qnull-path))
  (define ndb (hash "items" '((1 10 1 5 "a") (2 10 2 null "") (3 10 null 7 null))
                    "tags" '((101 10 1 "x"))))
  (define (ids p) (map car (run-q-conc `(filter ,p (scan "items")) ndb ns (hash "o" 2))))
  (check-equal? (ids '(= "score" 5)) '(1))
  (check-equal? (ids '(not (= "score" 5))) '(3))               ; NOT U = U: row 2 dropped
  (check-equal? (ids '(or (= "score" 5) (= "owner" 2))) '(1 2)) ; T, U OR T = T
  (check-equal? (ids '(and (= "owner" 2) (= "score" 7))) '())   ; U AND F = F, T AND U = U
  (check-equal? (ids '(not (and (= "owner" 9) (= "score" 7)))) '(1 2)) ; NOT(F AND U) = T; NOT(U AND T) = U
  (check-equal? (ids '(in "owner" (1 null))) '(1))
  (check-equal? (ids '(not (in "owner" (1 null)))) '())        ; NOT IN with NULL: never T
  (check-equal? (ids '(not (in "owner" (1 9)))) '(2))          ; NULL owner: U
  (check-equal? (ids '(in "owner" ((param "o" "int")))) '(2))
  (check-equal? (ids '(is-null "label")) '(3))                  ; '' is not NULL
  (check-equal? (ids '(not-null "score")) '(1 3))
  (check-equal? (ids '(is-null (= "score" 5))) '(2))             ; (NULL = 5) IS NULL is T
  (check-equal? (ids '(not-null (= "score" 5))) '(1 3))
  (check-equal? (ids '(in (= "score" 5) (#t))) '(1))
  (check-equal? (run-q-conc '(distinct (project ("owner") (scan "items")))
                            (hash "items" '((1 10 null 0 "a") (2 10 null 0 "b") (3 10 4 0 "c"))) ns (hash))
                '((null) (4)))
  (check-equal? (run-q-conc '(project ("id" "tag") (left-join (scan "items") (scan "tags") (= (col "r" "item_id") (col "l" "id"))))
                            ndb ns (hash))
                '((1 "x") (2 null) (3 null)))
  ;; G2-25′ aggregates: NULL skipped by count-col, sum, min, max (NULL when no non-NULL value); count
  ;; counts rows; a NULL key is one group; with no keys exactly one row, even over no rows.
  (define aggs '(("n" (count)) ("c" (count-col "score")) ("s" (sum "score")) ("lo" (min "score")) ("hi" (max "score"))))
  (check-equal? (run-q-conc `(group ("owner") () ,aggs (scan "items")) ndb ns (hash))
                '((1 1 1 5 5 5) (2 1 0 null null null) (null 1 1 7 7 7)))
  (check-equal? (run-q-conc `(group () () ,aggs (scan "items")) ndb ns (hash)) '((3 2 12 5 7)))
  (check-equal? (run-q-conc `(group () () ,aggs (filter #f (scan "items"))) ndb ns (hash)) '((0 0 null null null)))
  (check-equal? (run-q-conc `(group ("owner") () ,aggs (filter #f (scan "items"))) ndb ns (hash)) '())
  ;; a dependent column shows the row's value; a join's multiplicity is counted
  (check-equal? (run-q-conc '(group ("id") ("label") (("n" (count)) ("t" (count-col "tag")))
                                    (left-join (scan "items") (scan "tags") (= (col "r" "item_id") (col "l" "id"))))
                            (hash "items" '((1 10 1 5 "a") (2 10 2 null "")) "tags" '((101 10 1 "x") (102 10 1 "y"))) ns (hash))
                '((1 "a" 2 2) (2 "" 1 0)))

  ;; 9. G2-22b′ collated text (checks/qcoll schema: handles.handle utf8mb3_general_ci): Q-conc's key_c is
  ;;    q-coll's coll-key, so =, DISTINCT and fixpoint dedupe fold case, accents and trailing spaces.
  (define-runtime-path qcoll-path "../checks/qcoll/schema.json")
  (define cs (load-q-schema qcoll-path))
  (define hdb (hash "handles" '(("abc" 1) ("ABC " 2) ("Àbc" 3) ("abd" 4))
                    "words" '((1 "abc") (2 "ABC "))))
  (check-equal? (map cadr (run-q-conc '(filter (= "handle" (param "p" "text")) (scan "handles")) hdb cs (hash "p" "aBc  ")))
                '(1 2 3))
  ;; a key class shows its code point minimum ("ABC " < "abc" < "Àbc"), not its first row (class-rep)
  (check-equal? (run-q-conc '(distinct (project ("handle") (scan "handles"))) hdb cs (hash)) '(("ABC ") ("abd")))
  (check-equal? (run-q-conc '(group-sum ("handle") "owner" "s" (scan "handles")) hdb cs (hash)) '(("ABC " 6) ("abd" 4)))
  ;; G2-25′: `group` groups by key_c too and shows class-rep; aggregates over the class's rows
  (check-equal? (run-q-conc '(group ("handle") () (("n" (count)) ("lo" (min "owner")) ("hi" (max "owner"))) (scan "handles")) hdb cs (hash))
                '(("ABC " 3 1 3) ("abd" 1 4 4)))
  ;; ... so a finer collate after the dedupe sees the same member on every backend
  (check-equal? (run-q-conc '(filter (= (collate "handle" "utf8mb3_bin") (param "p" "text"))
                                     (group-sum ("handle") "owner" "s" (scan "handles")))
                            hdb cs (hash "p" "abc"))
                '())
  ;; plain text keeps exact equality
  (check-equal? (length (run-q-conc '(distinct (project ("word") (scan "words"))) hdb cs (hash))) 2)
  ;; an explicit collate compares under its collation: utf8mb3_bin keeps case, still PAD
  (check-equal? (map cadr (run-q-conc '(filter (= (collate "handle" "utf8mb3_bin") (param "p" "text")) (scan "handles"))
                                      hdb cs (hash "p" "abc ")))
                '(1))
  ;; Q-sym: a collated type's key is an uninterpreted function, so equal keys do not force equal values
  (define-symbolic a b integer?)
  (define k= (qdom-key= (make-Q-sym 1)))
  (check-true (sat? (solve (begin (assert (k= a b 'text:utf8mb3_general_ci)) (assert (! (= a b)))))))
  (check-false (sat? (solve (begin (assert (k= a b 'text)) (assert (! (= a b))))))))
