# Shared setup for the native ledger and simulator qualifications.
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
racket compiler/compiler.rkt --module ledger_ref specs/ledger.json "$out" specs/ledger-policy.rkt
racket compiler/rollout-compiler.rkt "$out"
sanitizers=address,undefined
case "$(uname -s):$(uname -r)" in Darwin:27.*) sanitizers=undefined;; esac
sanitized() {
  cc -std=c99 -Wall -Wextra -Werror -O2 -fsanitize="$sanitizers" \
    -fno-sanitize-recover=all -fno-omit-frame-pointer -I"$out" -Iworker worker/worker_app.c "$@"
}
