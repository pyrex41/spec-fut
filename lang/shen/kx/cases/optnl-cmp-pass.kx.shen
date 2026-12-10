(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (respond 201 1)))
(invariant i1 (about (op o)) (shape step) (claim (forall-row r issue post (true? (= r.name c)))) (expect pass))
