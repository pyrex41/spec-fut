(defmodule ledger_sup
  (behaviour supervisor)
  (export (start_link 1) (start_link 2) (init 1)))

(defun start_link (path)
  (start_link path (filename:join (filename:basedir 'user_data "spec-fut") "ledger.log")))
(defun start_link (path journal)
  (let ((file (filename:absname journal)))
    (supervisor:start_link (tuple 'global (tuple 'ledger_sup file)) 'ledger_sup (tuple path file))))
(defun init (path)
  (let ((child (tuple 'ledger
                      (tuple 'gen_server 'start_link (list 'ledger_ctl path '()))
                      'permanent 5000 'worker (list 'ledger_ctl))))
    (tuple 'ok (tuple (tuple 'one_for_one 3 10) (list child)))))
