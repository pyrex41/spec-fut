(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (update-dirty u issue (where (= id p)) (assign (name (some c)))
              (on (sql-err issue_id) (rollback-to sp) (delete d tag (where (= (col issue_id) p))))))
        (respond 200 u.last-id)))
