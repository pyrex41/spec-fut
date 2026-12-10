(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let-port ok perm check p) (tx (let-port ok2 perm check p)) (respond 201 1)))
