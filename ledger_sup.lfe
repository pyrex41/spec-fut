(defmodule ledger_sup
  (behaviour supervisor)
  (export (start_link 1) (init 1)))

(defun start_link (path) (supervisor:start_link 'ledger_sup path))
(defun init (path)
  (let ((child (tuple 'ledger
                      (tuple 'gen_server 'start_link (list 'ledger_ctl path '()))
                      'permanent 5000 'worker (list 'ledger_ctl))))
    (tuple 'ok (tuple (tuple 'one_for_one 3 10) (list child)))))
