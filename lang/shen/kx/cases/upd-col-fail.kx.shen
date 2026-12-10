(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (update-present u issue (where (and (= project_id p) (not-null pseq))) (assign (codex c) (pseq (some 1)))
              (touch (seq_num (add seq_num 1)))))
        (respond 200 u.affected)))
