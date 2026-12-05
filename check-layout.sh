#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
racket layout.rkt checkout.json "$work/checkout.css"
racket check-layout.rkt checkout.json "$work/checkout.css"
