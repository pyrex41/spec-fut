(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p) (seq_num (div 4 2))))) (respond 201 1)))
