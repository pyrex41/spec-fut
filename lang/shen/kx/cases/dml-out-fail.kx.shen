(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (insert ins issue (values (project_id p))) (respond 201 1)))
