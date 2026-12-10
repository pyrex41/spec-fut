(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (swallow (as orphan) (catches throwable)
              (update-present u issue (where (= id p)) (assign (state (enum st off))))))
        (respond 200 1)))
