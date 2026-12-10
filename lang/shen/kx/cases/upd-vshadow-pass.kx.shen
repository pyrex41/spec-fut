(op o (route post "/x") (pipeline) (input (p uid (in path)) (code t255 (in body)))
  (body (tx (update-present u issue (where (= project_id p)) (assign (code code))))
        (respond 200 u.affected)))
