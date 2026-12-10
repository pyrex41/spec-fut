(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (lock got issue-lock p) (unless (some-is got 1) (fail lock-busy))) (respond 201 1)))
