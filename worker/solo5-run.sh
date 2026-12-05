#!/bin/sh
set -eu
if [ "$#" -ne 2 ]; then
  echo "usage: $0 ledger.hvt|ledger.spt EXISTING_TAP_INTERFACE" >&2
  exit 2
fi
case "$1" in
  *.hvt) tender=solo5-hvt ;;
  *.spt) tender=solo5-spt ;;
  *) echo "unknown guest image suffix" >&2; exit 2 ;;
esac
exec "$tender" --net:service="$2" "$1"
