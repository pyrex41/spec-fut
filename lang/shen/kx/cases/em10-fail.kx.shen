(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let-port ok exec-post run p) (respond 201 1)))
