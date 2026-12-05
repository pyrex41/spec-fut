#lang racket
(provide policy fields)
;; label, signal, required phase, guard, simultaneous updates, host command
(define fields '(active phase remaining persisted evidence threshold mode version))
(define policy
  '((upgrade upgrade idle (> k 0) ((phase shadow) (remaining k) (threshold k) (mode equiv)) start_shadow)
    (upgrade_migrate upgrade_migrate idle (and (> k 0) (= version v1))
      ((phase shadow) (remaining k) (threshold k) (mode migrate)) start_shadow)
    (shadow_match shadow_match shadow (> remaining 1) ((remaining (- remaining 1))) commit_event)
    (shadow_promote shadow_match shadow (and (= remaining 1) (= mode equiv))
      ((active candidate) (persisted candidate) (phase idle) (remaining 0)
       (evidence (+ (- threshold remaining) 1))) commit_promote_and_close_old)
    (migrate_promote shadow_match shadow (and (= remaining 1) (= mode migrate))
      ((active candidate) (persisted candidate) (phase idle) (remaining 0)
       (evidence (+ (- threshold remaining) 1)) (version v2)) commit_promote_and_close_old)
    (shadow_mismatch shadow_mismatch shadow true ((phase idle) (remaining 0) (mode equiv)) close_shadow)
    (shadow_exit shadow_exit shadow true ((phase idle) (remaining 0) (mode equiv)) close_shadow)
    (active_crash_restart active_crash_restart any true
      ((active persisted) (phase idle) (remaining 0) (threshold evidence) (mode equiv)) stop_active)
    (event event idle true () commit_event)))
