(op o (route post "/x") (pipeline) (input (p uid (in path)) (code uid (in body)))
  (body (tx (update-present u issue (where (= project_id p)) (assign (code (col code)))))
        (respond 200 u.affected)))
