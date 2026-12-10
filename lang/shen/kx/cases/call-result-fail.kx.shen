(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (let a (nm c 1)) (let b (inc1 a)) (respond 201 b)))
