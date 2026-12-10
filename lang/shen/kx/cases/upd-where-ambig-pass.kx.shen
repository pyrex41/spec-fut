(op o (route post "/x") (pipeline) (input (id uid (in path)) (c t255 (in body)))
  (body (tx (update-present u issue (where (= (col id) (arg id))) (assign (code c))))
        (respond 200 u.affected)))
