\\ edge.g2s.shen -- the G-READ reader-edge module (G2S-04a; G2S-DAG row G2S-04a). tcb-report class: out
\\ (test input, never evidence). Read by both readers in suite gread (compiler/lang/g2s-kx.rkt); it is
\\ not typed. It holds the reader edges the M1a examples do not reach: -0 and leading zeros, the
\\ +-(2^61-1) lint bounds, 4-byte UTF-8 and a \\ inside a string, () (in a template body), a nested and/or, a 3-binding
\\ let, a template call inside another template's argument, a two-argument defn with a where guard,
\\ and a mysql-enum whose declaration order is not sorted.

(spec-module gread-edge (language g2s 1))

(type wide (int 64 signed (min -2305843009213693951) (max 2305843009213693951)))
(type small (int 8 signed (min -0) (max 007)))
(type kind (enum (storage mysql-enum) (zeta 1) (alpha 2) (mid 3)))
(type label (text (len 8 char) utf8mb4 utf8mb4_unicode_ci))
(http-error bad-edge (status 400))

(defn pick
  {i64 --> i64 --> i64}
  X Y -> X where (le X Y)
  _ Y -> (let A Y B (add A 1) C (sub B 1) C))

(syntax (inner Q) (read-one r Q ()))
(syntax (outer G Q) (seq (when G Q) (unless (and G (or G (or G G))) (fail bad-edge))))

(op edge-op
  (route get "/api/v3/edge/{id}" (constraint id "[0-9]+"))
  (input (id wide (in path)))
  (body
    (outer (or a (and b (and c d))) (inner q-edge))
    (respond 200 (record (s "é😀 \\ x") (n -0) (m 0042)))))
