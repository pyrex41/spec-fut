(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (update-dirty u issue (where (= id p)) (assign (name (some c)))
              (on (sql-err s) (let z 1) (fail db-rejected (cause s)))))
        (respond 200 u.last-id)))
