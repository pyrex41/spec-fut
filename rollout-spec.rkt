#lang racket
(provide policy fields)
;; event, required phase, guard, simultaneous updates, host command
(define fields '(active phase remaining persisted evidence threshold))
(define policy
  '((upgrade idle (> k 0) ((phase shadow) (remaining k) (threshold k)) start_shadow)
    (shadow_match shadow (> remaining 1) ((remaining (- remaining 1))) commit_event)
    (shadow_promote shadow (= remaining 1)
      ((active candidate) (persisted candidate) (phase idle) (remaining 0)
       (evidence (+ (- threshold remaining) 1))) commit_promote_and_close_old)
    (shadow_mismatch shadow true ((phase idle) (remaining 0)) close_shadow)
    (shadow_exit shadow true ((phase idle) (remaining 0)) close_shadow)
    (active_crash_restart any true ((active persisted) (phase idle) (remaining 0) (threshold evidence)) stop_active)
    (event idle true () commit_event)))
