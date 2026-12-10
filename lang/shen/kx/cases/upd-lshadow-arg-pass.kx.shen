(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (let code c) (update-dirty u issue (where (= project_id p)) (assign (name (some c))) (touch (code (arg code)))))
        (respond 200 u.affected)))
