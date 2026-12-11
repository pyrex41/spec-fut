#include <libpq-fe.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  char name[128];
  char *sql;
} QueryEntry;

static QueryEntry queries[128];
static int nqueries = 0;

static void die(const char *msg) {
  fprintf(stderr, "q_pg_runner: %s\n", msg);
  exit(1);
}

static char *dup_str(const char *s) {
  size_t n = strlen(s);
  char *p = malloc(n + 1);
  if (!p) die("out of memory");
  memcpy(p, s, n + 1);
  return p;
}

static void load_queries(const char *path) {
  FILE *f = fopen(path, "r");
  if (!f) die("cannot open queries_pg.sql");
  char line[4096];
  char cur_name[128] = {0};
  size_t cap = 4096, len = 0;
  char *buf = malloc(cap);
  if (!buf) die("out of memory");
  buf[0] = '\0';

  while (fgets(line, sizeof(line), f)) {
    if (strncmp(line, "-- name: ", 9) == 0) {
      if (cur_name[0] && len > 0) {
        if (nqueries >= 128) die("too many queries");
        snprintf(queries[nqueries].name, sizeof(queries[nqueries].name), "%s", cur_name);
        queries[nqueries].sql = dup_str(buf);
        nqueries++;
      }
      size_t n = strcspn(line + 9, "\r\n");
      if (n >= sizeof(cur_name)) n = sizeof(cur_name) - 1;
      memcpy(cur_name, line + 9, n);
      cur_name[n] = '\0';
      len = 0;
      buf[0] = '\0';
    } else if (strncmp(line, "--", 2) == 0) {
      continue;
    } else {
      size_t l = strlen(line);
      if (len + l + 1 > cap) {
        cap = (len + l + 1) * 2;
        buf = realloc(buf, cap);
        if (!buf) die("out of memory");
      }
      memcpy(buf + len, line, l + 1);
      len += l;
    }
  }
  if (cur_name[0] && len > 0) {
    if (nqueries >= 128) die("too many queries");
    snprintf(queries[nqueries].name, sizeof(queries[nqueries].name), "%s", cur_name);
    queries[nqueries].sql = dup_str(buf);
    nqueries++;
  }
  free(buf);
  fclose(f);
}

static const char *find_query(const char *name) {
  for (int i = 0; i < nqueries; i++) {
    if (strcmp(queries[i].name, name) == 0) return queries[i].sql;
  }
  fprintf(stderr, "q_pg_runner: query not found: %s\n", name);
  exit(1);
}

/* G2-21′: typed parameters. The plan spells each parameter TYPE:VALUE with the Q-IR type
 * (int, bool, text); each is bound with its PostgreSQL type OID (int8, bool, text), never left
 * for the server to infer. An unknown type is an error. */
#define OID_BOOL 16
#define OID_INT8 20
#define OID_TEXT 25
static unsigned int param_oid(const char *spec, size_t n) {
  if (n == 3 && strncmp(spec, "int", 3) == 0) return OID_INT8;
  if (n == 4 && strncmp(spec, "bool", 4) == 0) return OID_BOOL;
  if (n == 4 && strncmp(spec, "text", 4) == 0) return OID_TEXT;
  fprintf(stderr, "q_pg_runner: unknown parameter type in %s\n", spec);
  exit(1);
}

/* Racket prints booleans #t/#f; PostgreSQL's bool input is t/f. */
static const char *param_value(unsigned int oid, const char *v) {
  if (oid == OID_BOOL) {
    if (strcmp(v, "#t") == 0) return "t";
    if (strcmp(v, "#f") == 0) return "f";
  }
  return v;
}

/* G2-21′: S0-pg is set per session (PGOPTIONS, checks/lib-s0-pg.sh) and asserted in THIS session:
 * S0_PG_CHECK must be set and must return the single cell `ok`, else no query runs. */
static void assert_s0_pg(PGconn *conn) {
  const char *chk = getenv("S0_PG_CHECK");
  if (!chk || !chk[0]) die("S0_PG_CHECK is not set (source checks/lib-s0-pg.sh)");
  PGresult *res = PQexec(conn, chk);
  if (PQresultStatus(res) != PGRES_TUPLES_OK || PQntuples(res) != 1 || PQnfields(res) != 1) {
    fprintf(stderr, "q_pg_runner: S0-pg check failed: %s\n", PQerrorMessage(conn));
    exit(1);
  }
  if (strcmp(PQgetvalue(res, 0, 0), "ok") != 0) {
    fprintf(stderr, "q_pg_runner: %s\n", PQgetvalue(res, 0, 0));
    exit(1);
  }
  PQclear(res);
}

static int cmp_str_ptr(const void *a, const void *b) {
  const char *const *sa = (const char *const *)a;
  const char *const *sb = (const char *const *)b;
  return strcmp(*sa, *sb);
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: %s <conninfo> <queries_pg.sql> <plan-file>\n", argv[0]);
    return 2;
  }
  load_queries(argv[2]);

  PGconn *conn = PQconnectdb(argv[1]);
  if (PQstatus(conn) != CONNECTION_OK) {
    fprintf(stderr, "PQconnectdb failed: %s\n", PQerrorMessage(conn));
    PQfinish(conn);
    return 1;
  }
  assert_s0_pg(conn);

  FILE *pf = fopen(argv[3], "r");
  if (!pf) die("cannot open plan file");

  char line[4096];
  while (fgets(line, sizeof(line), pf)) {
    size_t nl = strcspn(line, "\r\n");
    line[nl] = '\0';
    if (line[0] == '\0') continue;

    char *toks[64];
    int ntoks = 0;
    char *p = line;
    while (p && ntoks < 64) {
      toks[ntoks++] = p;
      char *tab = strchr(p, '\t');
      if (tab) {
        *tab = '\0';
        p = tab + 1;
      } else {
        p = NULL;
      }
    }
    if (ntoks < 3) die("malformed plan line");
    const char *qname = toks[0];
    const char *label = toks[1];
    int nparams = atoi(toks[2]);
    if (ntoks != 3 + nparams || nparams > 60) die("plan parameter count mismatch");

    const char *param_values[60];
    unsigned int param_types[60];
    for (int i = 0; i < nparams; i++) {
      const char *spec = toks[3 + i];
      const char *colon = strchr(spec, ':');
      if (!colon) die("malformed param spec");
      param_types[i] = param_oid(spec, (size_t)(colon - spec));
      param_values[i] = param_value(param_types[i], colon + 1);
    }

    const char *sql = find_query(qname);
    PGresult *res = PQexecParams(conn, sql, nparams, nparams > 0 ? param_types : NULL,
                                 nparams > 0 ? param_values : NULL,
                                 NULL, NULL, 0);
    if (PQresultStatus(res) != PGRES_TUPLES_OK) {
      fprintf(stderr, "PQexecParams failed for %s: %s\nSQL:\n%s\n",
              qname, PQerrorMessage(conn), sql);
      PQclear(res);
      PQfinish(conn);
      return 1;
    }

    int nrows = PQntuples(res);
    int ncols = PQnfields(res);
    char **rows = nrows > 0 ? malloc((size_t)nrows * sizeof(char *)) : NULL;
    if (nrows > 0 && !rows) die("out of memory");

    for (int r = 0; r < nrows; r++) {
      size_t bcap = 256, blen = 0;
      char *rbuf = malloc(bcap);
      if (!rbuf) die("out of memory");
      rbuf[0] = '\0';
      for (int c = 0; c < ncols; c++) {
        /* G2-20: SQL NULL prints as \N (q-oracle.rkt prints the same), never as "". */
        const char *s = PQgetisnull(res, r, c) ? "\\N" : PQgetvalue(res, r, c);
        size_t sl = strlen(s);
        if (blen + sl + 2 > bcap) {
          bcap = (blen + sl + 2) * 2;
          rbuf = realloc(rbuf, bcap);
          if (!rbuf) die("out of memory");
        }
        if (c > 0) rbuf[blen++] = '|';
        memcpy(rbuf + blen, s, sl);
        blen += sl;
        rbuf[blen] = '\0';
      }
      rows[r] = rbuf;
    }
    PQclear(res);

    if (nrows > 1) qsort(rows, (size_t)nrows, sizeof(char *), cmp_str_ptr);
    printf("CASE %s %s\n", qname, label);
    for (int i = 0; i < nrows; i++) {
      puts(rows[i]);
      free(rows[i]);
    }
    puts("END");
    free(rows);
  }

  fclose(pf);
  PQfinish(conn);
  for (int i = 0; i < nqueries; i++) free(queries[i].sql);
  return 0;
}
