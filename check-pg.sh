#!/bin/sh
# Optional real PostgreSQL schema/transaction qualification in a private scratch DB.
set -eu
d=$(mktemp -d /tmp/spec-fut-postgres.XXXXXX)
trap 'pg_ctl -D "$d/data" -m fast -w stop >/dev/null 2>&1 || true; rm -rf "$d"' EXIT
initdb -D "$d/data" --auth=trust --no-locale >/dev/null
pg_ctl -D "$d/data" -l "$d/server.log" -o "-h '' -k '$d' -p 54198" -w start >/dev/null
export PGHOST="$d" PGPORT=54198 PGDATABASE=postgres
psql -X -v ON_ERROR_STOP=1 -f schema.sql >/dev/null
psql -X -v ON_ERROR_STOP=1 >/dev/null <<'SQL'
INSERT INTO leases VALUES ('ledger',1);
BEGIN;
SELECT epoch FROM leases WHERE ledger_id='ledger' FOR UPDATE;
INSERT INTO ledger_events(ledger_id,cmd_id,event,receipt) VALUES ('ledger','a','input','receipt');
INSERT INTO ledger_state VALUES ('ledger','state','worker1');
COMMIT;
BEGIN;
SELECT epoch FROM leases WHERE ledger_id='ledger' FOR UPDATE;
UPDATE leases SET epoch=2 WHERE ledger_id='ledger';
COMMIT;
DO $$
BEGIN
 IF (SELECT epoch FROM leases WHERE ledger_id='ledger') <> 2 THEN RAISE EXCEPTION 'epoch'; END IF;
 BEGIN
  INSERT INTO ledger_events(ledger_id,cmd_id,event,receipt) VALUES ('ledger','a','changed','wrong');
  RAISE EXCEPTION 'duplicate accepted';
 EXCEPTION WHEN unique_violation THEN NULL;
 END;
 IF (SELECT receipt FROM ledger_events WHERE ledger_id='ledger' AND cmd_id='a') <> 'receipt'::bytea THEN RAISE EXCEPTION 'receipt changed'; END IF;
END $$;
SQL
echo "PASS PostgreSQL schema, transaction and unique receipt constraint"
