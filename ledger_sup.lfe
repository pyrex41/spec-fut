(defmodule ledger_sup
  (behaviour supervisor)
  (export (start_link 1) (start_link 2) (start_link 3) (init 1)))

(defun start_link (path)
  (start_link path (filename:join (filename:basedir 'user_data "spec-fut") "ledger.log")))
(defun start_link
  ((path (= (tuple mod _) store)) (when (is_atom mod))
   (supervisor:start_link 'ledger_sup (tuple path store)))
  ((path journal)
  (let ((file (filename:absname journal)))
    (supervisor:start_link (tuple 'global (tuple 'ledger_sup file)) 'ledger_sup (tuple path file)))))
(defun start_link (path journal n)
  (let ((file (filename:absname journal)))
    (supervisor:start_link (tuple 'global (tuple 'ledger_sup file)) 'ledger_sup (tuple path (tuple file n)))))
(defun init (path)
  (let ((child (tuple 'ledger
                      (tuple 'gen_server 'start_link (list 'ledger_ctl path '()))
                      'transient 5000 'worker (list 'ledger_ctl))))
    (tuple 'ok (tuple (tuple 'one_for_one 3 10) (list child)))))
