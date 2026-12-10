(port dec (kind consume-decide) (delivery at-least-once) (op decide (in uid) (out boolean)) (phase pre-tx))
(op o (route post "/x") (pipeline) (input (p uid (in path)))
  (body (let-port d dec decide p) (respond 201 1)))
