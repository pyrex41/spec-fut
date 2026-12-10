(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p)) (on (sql-err s) (let z 1)))) (respond 201 1)))
