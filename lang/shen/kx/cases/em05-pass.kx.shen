(op o (route post "/x") (pipeline (dry-run (header "X") (outer-tx))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-legacy created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))
