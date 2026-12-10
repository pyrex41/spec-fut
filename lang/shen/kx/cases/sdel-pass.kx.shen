(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (soft-delete d issue (where (= id p)) (touch (state (enum st off)))))
        (respond 204 d.affected)))
