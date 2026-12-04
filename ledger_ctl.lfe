(defmodule ledger_ctl
  (behaviour gen_server)
  (export (init 1) (handle_call 3) (handle_info 2) (handle_cast 2)
          (terminate 2) (code_change 3)))

(defun worker (path)
  (open_port (tuple 'spawn_executable path) '(binary #(line 128) exit_status)))

(defun run (p b f e a)
  (port_command p (io_lib:format "~B ~B ~B ~B~n" (list b f e a)))
  (receive
    ((tuple p (tuple 'data (tuple 'eol line)))
     (let (((list x y z) (binary:split line #" " '(global))))
       (tuple (binary_to_integer x) (binary_to_integer y) (binary_to_integer z))))
    ((tuple p (tuple 'exit_status code)) (tuple 'failed code))
    (after 1000 'timeout)))

(defun close (p) (catch (port_close p)))
(defun init (path) (tuple 'ok (tuple (worker path) 'none 0 0 0)))
(defun handle_call
  (((tuple 'upgrade path n) _ (tuple p 'none 0 b f)) (when (is_integer n) (> n 0))
   (tuple 'reply 'shadowing (tuple p (worker path) n b f)))
  (((tuple 'event e a) _ (tuple p shadow n b f))
   (let ((ref (ledger_ref:step b f e a)))
     (case (=:= ref (run p b f e a))
       ('false (tuple 'stop 'active_divergence 'failed (tuple p shadow n b f)))
       ('true
        (let* (((tuple nb nf _) ref)
               (next (cond ((=:= shadow 'none) (tuple p 'none 0 nb nf))
                           ((=/= ref (catch (run shadow b f e a)))
                            (close shadow) (tuple p 'none 0 nb nf))
                           ((=:= n 1) (close p) (tuple shadow 'none 0 nb nf))
                           ('true (tuple p shadow (- n 1) nb nf)))))
          (tuple 'reply ref next))))))
  ((_ _ s) (tuple 'reply 'invalid s)))
(defun handle_info (_ s) (tuple 'noreply s))
(defun handle_cast (_ s) (tuple 'noreply s))
(defun terminate ((_ (tuple p shadow _ _ _)) (close p) (close shadow)))
(defun code_change (_ s _) (tuple 'ok s))
