(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (emit ev-legacy created (record (issue-id ins.last-id)) (phase legacy-in-tx)))
        (respond 201 1)))
