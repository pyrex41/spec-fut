(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p) (pseq (some 3)) (name none)))) (respond 201 1)))
