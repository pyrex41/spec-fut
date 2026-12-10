(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let a (pick3 1 2 3)) (respond 201 1)))
