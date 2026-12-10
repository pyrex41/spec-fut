(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (let a (inc1 c)) (respond 201 1)))
