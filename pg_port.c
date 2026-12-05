#include <libpq-fe.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Offline Erlang {packet, 4} libpq port bridge for ledger_store_pg.erl. */

#define CMD_BEGIN    1
#define CMD_COMMIT   2
#define CMD_ROLLBACK 3
#define CMD_QUERY    4

#define RSP_OK       0
#define RSP_UPDATED  1
#define RSP_ROWS     2
#define RSP_ERROR    255

#define PARAM_NULL   0
#define PARAM_INT64  1
#define PARAM_BYTEA  2

#define OID_BYTEA    17
#define OID_INT8     20
#define OID_INT4     23

typedef struct {
  uint8_t *data;
  size_t len;
  size_t cap;
} Buf;

static void buf_init(Buf *b) {
  b->cap = 256;
  b->len = 0;
  b->data = malloc(b->cap);
  if (!b->data) exit(1);
}

static void buf_reserve(Buf *b, size_t extra) {
  if (b->len + extra > b->cap) {
    while (b->len + extra > b->cap) b->cap *= 2;
    b->data = realloc(b->data, b->cap);
    if (!b->data) exit(1);
  }
}

static void buf_u8(Buf *b, uint8_t v) {
  buf_reserve(b, 1);
  b->data[b->len++] = v;
}

static void buf_u32(Buf *b, uint32_t v) {
  buf_reserve(b, 4);
  b->data[b->len++] = (uint8_t)(v >> 24);
  b->data[b->len++] = (uint8_t)(v >> 16);
  b->data[b->len++] = (uint8_t)(v >> 8);
  b->data[b->len++] = (uint8_t)(v);
}

static void buf_u64(Buf *b, uint64_t v) {
  buf_reserve(b, 8);
  for (int i = 7; i >= 0; i--) {
    b->data[b->len++] = (uint8_t)(v >> (i * 8));
  }
}

static void buf_bytes(Buf *b, const void *p, size_t n) {
  buf_reserve(b, n);
  if (n > 0) memcpy(b->data + b->len, p, n);
  b->len += n;
}

static int read_exact(uint8_t *dst, size_t n) {
  size_t got = 0;
  while (got < n) {
    size_t r = fread(dst + got, 1, n - got, stdin);
    if (r == 0) return 0;
    got += r;
  }
  return 1;
}

static int write_exact(const uint8_t *src, size_t n) {
  return fwrite(src, 1, n, stdout) == n && fflush(stdout) == 0;
}

static uint32_t get_u32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static int64_t get_i64(const uint8_t *p) {
  uint64_t v = 0;
  for (int i = 0; i < 8; i++) v = (v << 8) | (uint64_t)p[i];
  return (int64_t)v;
}

static void send_packet(const Buf *b) {
  uint8_t hdr[4];
  uint32_t n = (uint32_t)b->len;
  hdr[0] = (uint8_t)(n >> 24);
  hdr[1] = (uint8_t)(n >> 16);
  hdr[2] = (uint8_t)(n >> 8);
  hdr[3] = (uint8_t)(n);
  if (!write_exact(hdr, 4) || (n > 0 && !write_exact(b->data, n))) exit(1);
}

static void send_error(const char *msg) {
  Buf b;
  buf_init(&b);
  size_t n = strlen(msg);
  buf_u8(&b, RSP_ERROR);
  buf_u32(&b, (uint32_t)n);
  buf_bytes(&b, msg, n);
  send_packet(&b);
  free(b.data);
}

static void send_ok(void) {
  Buf b;
  buf_init(&b);
  buf_u8(&b, RSP_OK);
  send_packet(&b);
  free(b.data);
}

static void run_simple(PGconn *conn, const char *sql) {
  PGresult *res = PQexec(conn, sql);
  if (PQresultStatus(res) != PGRES_COMMAND_OK) {
    send_error(PQerrorMessage(conn));
  } else {
    send_ok();
  }
  PQclear(res);
}

static void handle_query(PGconn *conn, const uint8_t *pkt, size_t len) {
  size_t off = 1;
  if (off + 4 > len) { send_error("truncated sql length"); return; }
  uint32_t sql_len = get_u32(pkt + off);
  off += 4;
  if (off + sql_len + 4 > len) { send_error("truncated sql"); return; }
  char *sql = malloc(sql_len + 1);
  if (!sql) exit(1);
  memcpy(sql, pkt + off, sql_len);
  sql[sql_len] = '\0';
  off += sql_len;

  uint32_t nparams = get_u32(pkt + off);
  off += 4;
  if (nparams > 64) { free(sql); send_error("too many params"); return; }

  const char *values[64];
  int lengths[64];
  int formats[64];
  char int_bufs[64][32];

  for (uint32_t i = 0; i < nparams; i++) {
    if (off + 1 > len) { free(sql); send_error("truncated param tag"); return; }
    uint8_t tag = pkt[off++];
    if (tag == PARAM_NULL) {
      values[i] = NULL;
      lengths[i] = 0;
      formats[i] = 0;
    } else if (tag == PARAM_INT64) {
      if (off + 8 > len) { free(sql); send_error("truncated int64 param"); return; }
      int64_t v = get_i64(pkt + off);
      off += 8;
      snprintf(int_bufs[i], sizeof(int_bufs[i]), "%lld", (long long)v);
      values[i] = int_bufs[i];
      lengths[i] = (int)strlen(int_bufs[i]);
      formats[i] = 0;
    } else if (tag == PARAM_BYTEA) {
      if (off + 4 > len) { free(sql); send_error("truncated bytea length"); return; }
      uint32_t blen = get_u32(pkt + off);
      off += 4;
      if (off + blen > len) { free(sql); send_error("truncated bytea payload"); return; }
      values[i] = (const char *)(pkt + off);
      lengths[i] = (int)blen;
      formats[i] = 1;
      off += blen;
    } else {
      free(sql);
      send_error("unknown param tag");
      return;
    }
  }

  PGresult *res = PQexecParams(conn, sql, (int)nparams, NULL,
                               nparams > 0 ? values : NULL,
                               nparams > 0 ? lengths : NULL,
                               nparams > 0 ? formats : NULL,
                               1);
  free(sql);

  ExecStatusType st = PQresultStatus(res);
  if (st == PGRES_COMMAND_OK) {
    const char *t = PQcmdTuples(res);
    uint64_t count = (t && t[0]) ? (uint64_t)strtoull(t, NULL, 10) : 0;
    Buf b;
    buf_init(&b);
    buf_u8(&b, RSP_UPDATED);
    buf_u64(&b, count);
    send_packet(&b);
    free(b.data);
  } else if (st == PGRES_TUPLES_OK) {
    int nrows = PQntuples(res);
    int ncols = PQnfields(res);
    Buf b;
    buf_init(&b);
    buf_u8(&b, RSP_ROWS);
    buf_u32(&b, (uint32_t)nrows);
    buf_u32(&b, (uint32_t)ncols);
    for (int r = 0; r < nrows; r++) {
      for (int c = 0; c < ncols; c++) {
        if (PQgetisnull(res, r, c)) {
          buf_u8(&b, PARAM_NULL);
        } else {
          Oid oid = PQftype(res, c);
          const uint8_t *raw = (const uint8_t *)PQgetvalue(res, r, c);
          int rlen = PQgetlength(res, r, c);
          if (oid == OID_INT8 && rlen == 8) {
            buf_u8(&b, PARAM_INT64);
            buf_bytes(&b, raw, 8);
          } else if (oid == OID_INT4 && rlen == 4) {
            int32_t v32 = (int32_t)get_u32(raw);
            buf_u8(&b, PARAM_INT64);
            buf_u64(&b, (uint64_t)(int64_t)v32);
          } else {
            buf_u8(&b, PARAM_BYTEA);
            buf_u32(&b, (uint32_t)rlen);
            buf_bytes(&b, raw, (size_t)rlen);
          }
        }
      }
    }
    send_packet(&b);
    free(b.data);
  } else {
    send_error(PQerrorMessage(conn));
  }
  PQclear(res);
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: %s <conninfo>\n", argv[0]);
    return 2;
  }
  PGconn *conn = PQconnectdb(argv[1]);
  if (PQstatus(conn) != CONNECTION_OK) {
    fprintf(stderr, "pg_port: connect failed: %s\n", PQerrorMessage(conn));
    PQfinish(conn);
    return 1;
  }

  uint8_t hdr[4];
  while (read_exact(hdr, 4)) {
    uint32_t len = get_u32(hdr);
    if (len == 0 || len > 16 * 1024 * 1024) {
      send_error("invalid packet size");
      break;
    }
    uint8_t *pkt = malloc(len);
    if (!pkt) exit(1);
    if (!read_exact(pkt, len)) {
      free(pkt);
      break;
    }
    switch (pkt[0]) {
      case CMD_BEGIN:    run_simple(conn, "BEGIN"); break;
      case CMD_COMMIT:   run_simple(conn, "COMMIT"); break;
      case CMD_ROLLBACK: run_simple(conn, "ROLLBACK"); break;
      case CMD_QUERY:    handle_query(conn, pkt, len); break;
      default:           send_error("unknown command"); break;
    }
    free(pkt);
  }

  PQfinish(conn);
  return 0;
}
