(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p)))
            (tx (emit ev-post created (record (issue-id p)) (phase post-commit))))
        (respond 201 1)))
