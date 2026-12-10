(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (swallow (as t1) (catches everything) (default v 0) (let-port ok perm check p)) (respond 201 1)))
