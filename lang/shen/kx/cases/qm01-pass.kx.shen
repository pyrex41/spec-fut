(op o (route post "/x") (pipeline) (input (p uid (in path))) (body (respond 201 1)))
(invariant i1 (about (op o)) (shape step) (claim (forall-row r issue post (not (= r.seq_num 1)))) (expect pass))
