(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (insert ins tag (values (issue_id (some p)) (note (some c)))
              (on (sql-err issue_id) (rollback-to sp) (delete d tag (where (= (col issue_id) p))))))
        (respond 200 ins.last-id)))
