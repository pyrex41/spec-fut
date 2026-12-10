(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (read-one mp q-max (p)) (let n (get-or mp.m 0)) (respond 201 1)))
