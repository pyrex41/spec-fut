#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
racket compiler/layout.rkt specs/checkout.json "$work/checkout.css"
racket checks/check-layout.rkt specs/checkout.json "$work/checkout.css"
