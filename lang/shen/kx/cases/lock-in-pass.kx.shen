(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (lock got issue-lock p)) (respond 201 1)))
