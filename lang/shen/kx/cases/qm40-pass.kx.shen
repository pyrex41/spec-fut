(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p)) (on (sql-err s) (fail db-rejected (cause s))))) (respond 201 1)))
