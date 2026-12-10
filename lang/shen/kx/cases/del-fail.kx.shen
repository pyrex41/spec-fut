(op o (route post "/x") (pipeline) (input (p uid (in path)) (c t255 (in body)))
  (body (tx (delete d tagz (where (= issue_id p)) (on (sql-err s) (fail db-rejected (cause s)))))
        (respond 204 d.affected)))
