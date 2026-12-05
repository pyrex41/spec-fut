#lang racket
(provide schema)
(define schema
  (string-append
   "CREATE TABLE IF NOT EXISTS leases (ledger_id BYTEA PRIMARY KEY, epoch BIGINT NOT NULL CHECK (epoch >= 0));\n"
   "CREATE TABLE IF NOT EXISTS ledger_state (ledger_id BYTEA PRIMARY KEY REFERENCES leases(ledger_id), state BYTEA NOT NULL, active_worker BYTEA NOT NULL);\n"
   "CREATE TABLE IF NOT EXISTS ledger_events (event_id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY, ledger_id BYTEA NOT NULL REFERENCES leases(ledger_id), cmd_id BYTEA, event BYTEA NOT NULL, receipt BYTEA NOT NULL, UNIQUE(ledger_id, cmd_id));\n"))
(module+ main (display schema))
