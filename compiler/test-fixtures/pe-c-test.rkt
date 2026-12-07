#lang racket/base
;; TEST-ONLY (G1-11a, cut over at G1-12). The residual's C lowering on the
;; shipped specs, v1 and v2, through compile-ledger (the CLI's code path; since
;; G1-12 the residual is the only backend):
;;
;;  (1) compile-ledger takes no backend keyword, prints nothing, and writes
;;      exactly kernel.c, account_capacity.h, <module>.erl, <module>.rir,
;;      evidence/obligations.json and evidence/tv-time.json at the top level of
;;      <out> (no pe/ directory);
;;  (2) account_capacity.h is the flat-word ABI header (G1-14), pinned byte for
;;      byte: ABI_IN_WORDS 2N+4, ABI_OUT_WORDS 2N+1, the per-name word offsets
;;      in the 4fa3461 frame order (b[N] f[N] e from to a; b[N] f[N] tag), so the
;;      wire bytes are unchanged, the field bounds, the tag, and the two word-array
;;      frames; there is no NUM_ACCOUNTS (the c_aliases shim is gone);
;;  (3) kernel.c defines only static functions, kir_step, kir_valid, abi_valid
;;      and abi_step, and none of the old template's C type names;
;;  (4) worker/worker_app.c builds against <out> with
;;      -std=c99 -Wall -Wextra -Werror at -O0 and -O2 with UBSan
;;      (-fno-sanitize-recover=all), and its object exports exactly one global
;;      symbol, worker_app (`nm`);
;;  (5) the built worker answers a pinned-seed corpus (every row id, unknown ids,
;;      indices in and out of range, amounts 0 / negative / near int64 max,
;;      frozen accounts) exactly as k-step under D-conc over the verified
;;      clauses does (the oracle's semantics), and exits 2 on a frame outside the
;;      signature domain.
;; The 10k-corpus cmp against oracle-expected and the v2 cmp against the v2
;; golden oracle-expected run in checks/check-ledger.sh, as do the v2 object's
;; nm check and the double-compile determinism compare.
;;
;; It names ledger fields, so it lives under test-fixtures/ (the emitters stay
;; app-neutral). Never require it outside a `test` submodule.
(module+ test
  (require rackunit json racket/runtime-path racket/list racket/string racket/file
           racket/port racket/path racket/match
           (only-in racket/base sha256-bytes) (only-in file/sha1 bytes->hex-string)
           "../compiler.rkt" "../kir-sig.rkt" "../kir-interp.rkt" "../kir-dom.rkt"
           (only-in "../sequent.rkt" hi) (only-in rosette current-bitwidth)
           (only-in "../../specs/ledger-policy.rkt" rules))
  (current-bitwidth #f)

  (define-runtime-path v1-path "../../specs/ledger.json")
  (define-runtime-path v2-path "../../specs/ledger-v2.json")
  (define-runtime-path worker-dir "../../worker")
  (define (load p) (call-with-input-file p read-json))

  (define (tool name)
    (or (let ([env (getenv (string-upcase name))]) (and env (find-executable-path env)))
        (find-executable-path name)
        (error 'pe-c-test "~a not found on PATH" name)))
  (define cc (tool "cc"))
  (define nm (tool "nm"))
  ;; -> (values exit-code stdout stderr). stdin and stderr go through files, so a
  ;; child that exits early (or writes a lot to stderr) cannot block or break us.
  (define (run exe args [stdin ""])
    (define in-file (make-temporary-file "pe-c-in~a"))
    (define err-file (make-temporary-file "pe-c-err~a"))
    (display-to-file stdin in-file #:exists 'truncate)
    (define-values (rc o)
      (call-with-input-file in-file
        (lambda (in)
          (call-with-output-file err-file #:exists 'truncate
            (lambda (err)
              (define-values (p out _in _err) (apply subprocess #f in err exe args))
              (define o (port->string out))
              (subprocess-wait p)
              (close-input-port out)
              (values (subprocess-status p) o))))))
    (define e (file->string err-file))
    (delete-file in-file)
    (delete-file err-file)
    (values rc o e))
  (define (check-run label exe args [stdin ""])
    (define-values (rc o e) (run exe args stdin))
    (unless (zero? rc) (eprintf "~a: rc=~a\n~a~a\n" label rc o e))
    (check-equal? rc 0 label)
    o)

  (define tmp (make-temporary-directory "g1-12-c~a"))
  (define (rel-files dir)
    (sort (for/list ([p (in-directory dir)] #:when (file-exists? p))
            (path->string (find-relative-path dir p)))
          string<?))

  ;; (1) The CLI's only shape: no keyword arguments (the --backend switch is gone).
  (let-values ([(required allowed) (procedure-keywords compile-ledger)])
    (check-equal? (list required allowed) '(() ()) "compile-ledger takes no keyword arguments"))

  (for ([spec-path (list v1-path v2-path)] [tag '("v1" "v2")])
    (define spec (load spec-path))
    (define s (parse-signature spec))
    (define n (hash-ref spec 'accounts))
    (define module-name (hash-ref spec 'module "ledger_ref"))
    (define out (build-path tmp tag))
    (define label (format "~a (~a)" tag module-name))

    ;; (1)
    (check-equal? (with-output-to-string (lambda () (compile-ledger spec out rules))) ""
                  (format "~a: compile-ledger prints nothing" label))
    (check-equal? (rel-files out)
                  (sort (list "account_capacity.h" "kernel.c" (format "~a.erl" module-name)
                              (format "~a.rir" module-name)
                              "evidence/obligations.json" "evidence/tv-time.json")
                        string<?)
                  (format "~a: exactly the six artifacts, at the top level of <out>" label))

    ;; (2)
    (check-equal? (file->string (build-path out "account_capacity.h"))
                  (string-append
                   "/* Generated K-IR ABI. DO NOT EDIT. */\n"
                   "#ifndef KIR_ABI_H\n#define KIR_ABI_H\n#include <stdint.h>\n"
                   (format "#define ABI_IN_WORDS ~a\n#define ABI_OUT_WORDS ~a\n#define ABI_STATE_WORDS ~a\n"
                           (+ (* 2 n) 4) (+ (* 2 n) 1) (* 2 n))
                   (format "#define ABI_TAG_OFF ~a\n#define ABI_TAG_REJECT INT64_C(-1)\n" (* 2 n))
                   (format "#define ABI_balances_OFF 0\n#define ABI_balances_LEN ~a\n" n)
                   "#define ABI_balances_MIN INT64_C(0)\n#define ABI_balances_MAX INT64_C(9223372036854775807)\n"
                   (format "#define ABI_frozen_OFF ~a\n#define ABI_frozen_LEN ~a\n" n n)
                   "#define ABI_frozen_MIN INT64_C(0)\n#define ABI_frozen_MAX INT64_C(1)\n"
                   (format "#define ABI_event_OFF ~a\n#define ABI_from_OFF ~a\n#define ABI_to_OFF ~a\n#define ABI_amount_OFF ~a\n"
                           (* 2 n) (+ (* 2 n) 1) (+ (* 2 n) 2) (+ (* 2 n) 3))
                   "#define ABI_STATE(X) X(balances) X(frozen)\n"
                   "typedef struct { int64_t w[ABI_IN_WORDS]; } InputFrame;\n"
                   "typedef struct { int64_t w[ABI_OUT_WORDS]; } OutputFrame;\n"
                   "#endif\n")
                  (format "~a: account_capacity.h = the flat-word ABI of the signature" label))

    ;; (3)
    (define kernel (file->string (build-path out "kernel.c")))
    (define top-level (filter (lambda (l) (regexp-match? #px"^[A-Za-z_]" l)) (string-split kernel "\n")))
    (check-true (andmap (lambda (l) (string-prefix? l "static ")) top-level)
                (format "~a: every top-level definition is static" label))
    (check-equal? (for/list ([l top-level]) (cadr (regexp-match #px"([a-z_]+)\\(" l)))
                  '("kir_step" "kir_valid" "abi_valid" "abi_step"))
    (for ([type '("AccountArray" "LedgerState" "set_cell")])
      (check-false (string-contains? kernel type) (format "~a: no ~a in kernel.c" label type)))

    ;; (4)
    (define warn '("-std=c99" "-Wall" "-Wextra" "-Werror"))
    (define san '("-fsanitize=undefined" "-fno-sanitize-recover=all" "-fno-omit-frame-pointer"))
    (define incs (list (format "-I~a" out) (format "-I~a" worker-dir)))
    (define app (path->string (build-path worker-dir "worker_app.c")))
    (define posix (path->string (build-path worker-dir "platform_posix.c")))
    (define workers
      (for/list ([opt '("-O0" "-O2")])
        (define exe (build-path tmp (format "~a-worker~a" tag opt)))
        (check-run (format "~a: cc ~a UBSan -Werror" label opt) cc
                   (append warn (list opt) san incs (list app posix "-o" (path->string exe))))
        exe))
    (define obj (path->string (build-path tmp (format "~a-worker.o" tag))))
    (check-run (format "~a: cc -c" label) cc (append warn incs (list "-c" app "-o" obj)))
    (define globals
      (for*/list ([line (string-split (check-run (format "~a: nm" label) nm (list "-g" obj)) "\n")]
                  [m (in-value (regexp-match #px"^\\S*\\s+([A-TV-Z])\\s+(\\S+)$" line))]
                  #:when m)
        (regexp-replace #rx"^_" (third m) "")))
    (check-equal? globals '("worker_app") (format "~a: the only global symbol is worker_app" label))

    ;; (5)
    (define clauses (checked-ledger spec rules))
    (define rows (length (hash-ref spec 'transitions)))
    (random-seed 1105)
    (define (pick xs) (list-ref xs (random (length xs))))
    (define (cell-value) (pick (list 0 1 10 99 1000 (random 5000) (- hi 5) (- hi 1) hi)))
    (define frames
      (for/list ([k (in-range 3000)])
        (define b (for/list ([_ n]) (cell-value)))
        (define f (for/list ([_ n]) (if (< (random 10) 4) 1 0)))
        (define e (if (< k (* 4 (+ rows 3))) (- (modulo k (+ rows 3)) 1) (- (random (+ rows 3)) 1)))
        (list b f e
              (- (random (+ n 2)) 1) (- (random (+ n 2)) 1)
              (pick (list 0 1 -1 5 50 (random 2000) (- (random 200) 50) (- hi 1) hi)))))
    (define (line xs) (string-join (map number->string xs) " "))
    (define input (string-append* (for/list ([fr frames]) (match-define (list b f e from to a) fr)
                                    (string-append (line (append b f (list e from to a))) "\n"))))
    (define expected
      (string-append*
       (for/list ([fr frames])
         (match-define (list b f e from to a) fr)
         (match-define (list nb nf t) (k-step D-conc s clauses (k-env s (list b f) e (list from to a))))
         (string-append (string-append* (for/list ([x (append nb nf)]) (format "~a " x))) (format "~a\n" t)))))
    ;; #f, or the first differing reply as (frame-number got expected).
    (define (first-diff got want)
      (define gs (string-split got "\n" #:trim? #f))
      (define ws (string-split want "\n" #:trim? #f))
      (or (for/first ([g gs] [w ws] [k (in-naturals)] #:unless (equal? g w)) (list k g w))
          (and (not (= (length gs) (length ws))) (list (min (length gs) (length ws)) 'replies (length gs) 'of (length ws)))))
    (for ([exe workers])
      (define-values (rc got err) (run exe '() input))
      (check-equal? (list rc (first-diff got expected) err) (list 0 #f "")
                    (format "~a: worker = k-step (D-conc) on 3000 frames (~a)" label exe)))
    ;; A frame outside the signature domain (negative cell) ends the worker with 2.
    (define-values (rc o _e)
      (run (first workers) '() (string-append (line (append (cons -1 (make-list (sub1 n) 0)) (make-list n 0) '(0 0 0 1))) "\n")))
    (check-equal? (list rc o) '(2 "") (format "~a: invalid state -> exit 2, no reply" label)))

  (delete-directory/files tmp))
