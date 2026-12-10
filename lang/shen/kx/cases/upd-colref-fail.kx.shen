(op o (route post "/x") (pipeline) (input (p uid (in path)) (seq_num t255 (in body)))
  (body (tx (update-present u issue (where (and (= project_id p) (= (col seq_num) "x"))) (assign (code "y"))))
        (respond 200 u.affected)))
