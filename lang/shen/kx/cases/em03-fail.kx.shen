(port ev-pre (kind enqueue) (delivery at-least-once) (op check (in uid) (out boolean)) (phase pre-tx))
(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let-port ok ev-pre check p) (unless ok (fail lock-busy)) (respond 201 1)))
