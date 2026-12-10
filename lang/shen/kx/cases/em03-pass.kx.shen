(port rd-pre (kind control-read) (delivery at-least-once) (op check (in uid) (out boolean)) (phase pre-tx))
(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let-port ok rd-pre check p) (unless ok (fail lock-busy)) (respond 201 1)))
