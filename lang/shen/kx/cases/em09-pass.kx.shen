(port rd-dec (kind control-read) (delivery at-least-once) (op decide (in uid) (out boolean)) (phase pre-tx))
(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let-port d rd-dec decide p) (respond 201 1)))
