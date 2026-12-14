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

/* Print a result's rows: cells joined by '|', SQL NULL as \N (G2-20), rows sorted by strcmp. */
static void print_sorted_rows(PGresult *res) {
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
  if (nrows > 1) qsort(rows, (size_t)nrows, sizeof(char *), cmp_str_ptr);
  for (int i = 0; i < nrows; i++) {
    puts(rows[i]);
    free(rows[i]);
  }
  free(rows);
}

/* ---------------------------------------------------------------------------------------------
 * G2-23′: --tx mode, the strict corpus (checks/qstrict.rkt writes the script; q-render.rkt
 * render-pg-tx renders its STMT lines). One TAB-separated directive per line:
 *   CASE name                 print "CASE name"; a new case (not aborted)
 *   EXEC sql                  run sql (autocommit); it must succeed
 *   SEED sql n p1..pn         run sql with n untyped parameters (\N = NULL); it must succeed
 *   BEGIN                     start the case's transaction
 *   STMT i catch pre ok err sql n p1..pn
 *                             skipped once the case is aborted. Run pre ("-" = none), then sql;
 *                             on success print "STMT i ok" and run ok; on an error print
 *                             "STMT i err SQLSTATE CONSTRAINT" (constraint "-" when none), then:
 *                             SQLSTATE in the comma list catch -> run err and go on; otherwise
 *                             the op fails: run "SELECT 1" and print "PROBE <its SQLSTATE or ok>"
 *                             (in an aborted transaction PG answers 25P02), ROLLBACK, print
 *                             "OUTCOME rollback i", and mark the case aborted
 *   COMMIT                    unless aborted: COMMIT, print "OUTCOME commit" (or
 *                             "OUTCOME rollback-at-commit" when PG answers ROLLBACK)
 *   DUMP table sql            print "TABLE table" and sql's rows (print_sorted_rows)
 *   END                       print "END"
 * G2-40′ (checks/qstrict.rkt lock-render; q-render.rkt render-pg-op), a second session B:
 *   LOCK i sql n p1..pn       skipped once aborted. sql returns one cell (q_lock: 0 or 1): print
 *                             "LOCK i <cell>"; on an error print "LOCK i err SQLSTATE -" and fail
 *                             the op as a STMT error outside catch does (PROBE, ROLLBACK, OUTCOME)
 *   TX i sql                  skipped once aborted; run sql (op savepoint), must succeed; "TX i ok"
 *   B sql                     run sql on session B (autocommit, S0-pg asserted), must succeed
 *   QB label sql              run sql on session B, print "label <its one cell>"
 *   QA label sql              run sql on this session, print "label <its one cell>"
 *   AFTER sql                 run sql on this session after the case's outcome (both paths)
 * G2-39′ (checks/qstrict.rkt, suite tx):
 *   a STMT whose sql returns one row (render-pg-dml #:result?) also prints
 *                             "RESULT i c1 c2 c3" after "STMT i ok" (SQL NULL as "-")
 *   BEGIN                     also clears the aborted mark (a case may hold several transactions)
 *   ON s sql                  run sql on session s (A, the main one, or B, a second connection
 *                             opened on first use, S0-pg asserted on it too); it must succeed
 *   ASK s sql                 print "ROWS s" and sql's rows on session s (print_sorted_rows)
 *   BDML sql n p1..pn         run sql with parameters on session B (autocommit); it must succeed
 * Parameters are bound with no type (paramTypes NULL): the rendered CAST gives each its type. */
static void exec_ok(PGconn *conn, const char *sql) {
  PGresult *res = PQexec(conn, sql);
  ExecStatusType st = PQresultStatus(res);
  if (st != PGRES_COMMAND_OK && st != PGRES_TUPLES_OK) {
    fprintf(stderr, "q_pg_runner --tx: %s failed: %s\n", sql, PQerrorMessage(conn));
    exit(1);
  }
  PQclear(res);
}

static int split_tabs(char *line, char **toks, int max) {
  int n = 0;
  char *p = line;
  while (p && n < max) {
    toks[n++] = p;
    char *tab = strchr(p, '\t');
    if (tab) {
      *tab = '\0';
      p = tab + 1;
    } else {
      p = NULL;
    }
  }
  if (p) die("too many fields on a script line");
  return n;
}

static PGresult *exec_with_params(PGconn *conn, char **toks, int ntoks, int at) {
  const char *vals[64];
  if (ntoks < at + 2) die("malformed statement line");
  int np = atoi(toks[at + 1]);
  if (np < 0 || np > 64 || ntoks != at + 2 + np) die("statement parameter count mismatch");
  for (int i = 0; i < np; i++) vals[i] = strcmp(toks[at + 2 + i], "\\N") == 0 ? NULL : toks[at + 2 + i];
  return PQexecParams(conn, toks[at], np, NULL, np > 0 ? vals : NULL, NULL, NULL, 0);
}

static int in_list(const char *list, const char *st) {
  size_t n = strlen(st);
  const char *p = list;
  if (strcmp(list, "-") == 0) return 0;
  while (*p) {
    const char *e = strchr(p, ',');
    size_t len = e ? (size_t)(e - p) : strlen(p);
    if (len == n && strncmp(p, st, n) == 0) return 1;
    if (!e) break;
    p = e + 1;
  }
  return 0;
}

static void print_cell(PGconn *conn, const char *label, const char *sql) {
  PGresult *res = PQexec(conn, sql);
  if (PQresultStatus(res) != PGRES_TUPLES_OK || PQntuples(res) != 1 || PQnfields(res) != 1) {
    fprintf(stderr, "q_pg_runner --tx: %s: one cell expected: %s\n", sql, PQerrorMessage(conn));
    exit(1);
  }
  printf("%s %s\n", label, PQgetisnull(res, 0, 0) ? "\\N" : PQgetvalue(res, 0, 0));
  PQclear(res);
}

static void fail_op(PGconn *conn, const char *i) {
  PGresult *pr = PQexec(conn, "SELECT 1");
  const char *ps = PQresultStatus(pr) == PGRES_TUPLES_OK ? "ok" : PQresultErrorField(pr, PG_DIAG_SQLSTATE);
  printf("PROBE %s\n", ps ? ps : "?????");
  PQclear(pr);
  exec_ok(conn, "ROLLBACK");
  printf("OUTCOME rollback %s\n", i);
}

static PGconn *session_b(const char *conninfo, PGconn **b) {
  if (!*b) {
    *b = PQconnectdb(conninfo);
    if (PQstatus(*b) != CONNECTION_OK) die("session B: PQconnectdb failed");
    assert_s0_pg(*b);
  }
  return *b;
}

static int run_tx(const char *conninfo, const char *script) {
  PGconn *conn = PQconnectdb(conninfo);
  if (PQstatus(conn) != CONNECTION_OK) {
    fprintf(stderr, "PQconnectdb failed: %s\n", PQerrorMessage(conn));
    PQfinish(conn);
    return 1;
  }
  assert_s0_pg(conn);
  FILE *f = fopen(script, "r");
  if (!f) die("cannot open the --tx script");
  static char line[65536];
  int aborted = 0;
  PGconn *b = NULL;
  while (fgets(line, sizeof(line), f)) {
    size_t nl = strcspn(line, "\r\n");
    if (line[nl] == '\0' && !feof(f)) die("script line too long");
    line[nl] = '\0';
    if (line[0] == '\0') continue;
    char *toks[80];
    int n = split_tabs(line, toks, 80);
    const char *d = toks[0];
    if (strcmp(d, "CASE") == 0 && n == 2) {
      printf("CASE %s\n", toks[1]);
      aborted = 0;
    } else if (strcmp(d, "EXEC") == 0 && n == 2) {
      exec_ok(conn, toks[1]);
    } else if (strcmp(d, "SEED") == 0) {
      PGresult *res = exec_with_params(conn, toks, n, 1);
      if (PQresultStatus(res) != PGRES_COMMAND_OK) {
        fprintf(stderr, "q_pg_runner --tx: seed failed: %s\nSQL: %s\n", PQerrorMessage(conn), toks[1]);
        exit(1);
      }
      PQclear(res);
    } else if (strcmp(d, "BEGIN") == 0 && n == 1) {
      exec_ok(conn, "BEGIN");
      aborted = 0;
    } else if ((strcmp(d, "ON") == 0 || strcmp(d, "ASK") == 0) && n == 3) {
      PGconn *c = conn;
      if (strcmp(toks[1], "B") == 0) {
        c = session_b(conninfo, &b);
      } else if (strcmp(toks[1], "A") != 0) {
        die("unknown session");
      }
      if (d[0] == 'O') {
        exec_ok(c, toks[2]);
      } else {
        PGresult *res = PQexec(c, toks[2]);
        if (PQresultStatus(res) != PGRES_TUPLES_OK) {
          fprintf(stderr, "q_pg_runner --tx: ASK failed: %s\nSQL: %s\n", PQerrorMessage(c), toks[2]);
          exit(1);
        }
        printf("ROWS %s\n", toks[1]);
        print_sorted_rows(res);
        PQclear(res);
      }
    } else if (strcmp(d, "BDML") == 0) {
      PGconn *cb = session_b(conninfo, &b);
      PGresult *res = exec_with_params(cb, toks, n, 1);
      ExecStatusType bst = PQresultStatus(res);
      if (bst != PGRES_COMMAND_OK && bst != PGRES_TUPLES_OK) {
        fprintf(stderr, "q_pg_runner --tx: BDML failed: %s\nSQL: %s\n", PQerrorMessage(cb), toks[1]);
        exit(1);
      }
      PQclear(res);
    } else if (strcmp(d, "STMT") == 0) {
      if (n < 8) die("malformed STMT line");
      if (aborted) continue;
      const char *i = toks[1], *catch = toks[2], *pre = toks[3], *ok = toks[4], *err = toks[5];
      if (strcmp(pre, "-") != 0) exec_ok(conn, pre);
      PGresult *res = exec_with_params(conn, toks, n, 6);
      ExecStatusType st = PQresultStatus(res);
      if (st == PGRES_COMMAND_OK || st == PGRES_TUPLES_OK) {
        printf("STMT %s ok\n", i);
        if (st == PGRES_TUPLES_OK && PQntuples(res) == 1) {
          printf("RESULT %s", i);
          for (int c = 0; c < PQnfields(res); c++)
            printf(" %s", PQgetisnull(res, 0, c) ? "-" : PQgetvalue(res, 0, c));
          printf("\n");
        }
        PQclear(res);
        if (strcmp(ok, "-") != 0) exec_ok(conn, ok);
      } else {
        const char *state = PQresultErrorField(res, PG_DIAG_SQLSTATE);
        const char *con = PQresultErrorField(res, PG_DIAG_CONSTRAINT_NAME);
        char sbuf[8];
        snprintf(sbuf, sizeof(sbuf), "%s", state ? state : "?????");
        printf("STMT %s err %s %s\n", i, sbuf, con ? con : "-");
        PQclear(res);
        if (in_list(catch, sbuf)) {
          if (strcmp(err, "-") != 0) exec_ok(conn, err);
        } else {
          PGresult *pr = PQexec(conn, "SELECT 1");
          const char *ps = PQresultStatus(pr) == PGRES_TUPLES_OK ? "ok" : PQresultErrorField(pr, PG_DIAG_SQLSTATE);
          printf("PROBE %s\n", ps ? ps : "?????");
          PQclear(pr);
          exec_ok(conn, "ROLLBACK");
          printf("OUTCOME rollback %s\n", i);
          aborted = 1;
        }
      }
    } else if (strcmp(d, "COMMIT") == 0 && n == 1) {
      if (!aborted) {
        PGresult *res = PQexec(conn, "COMMIT");
        if (PQresultStatus(res) != PGRES_COMMAND_OK) {
          fprintf(stderr, "q_pg_runner --tx: COMMIT failed: %s\n", PQerrorMessage(conn));
          exit(1);
        }
        printf("OUTCOME %s\n", strcmp(PQcmdStatus(res), "COMMIT") == 0 ? "commit" : "rollback-at-commit");
        PQclear(res);
      }
    } else if (strcmp(d, "DUMP") == 0 && n == 3) {
      PGresult *res = PQexec(conn, toks[2]);
      if (PQresultStatus(res) != PGRES_TUPLES_OK) {
        fprintf(stderr, "q_pg_runner --tx: dump failed: %s\n", PQerrorMessage(conn));
        exit(1);
      }
      printf("TABLE %s\n", toks[1]);
      print_sorted_rows(res);
      PQclear(res);
    } else if (strcmp(d, "LOCK") == 0 && n >= 4) {
      if (aborted) continue;
      PGresult *res = exec_with_params(conn, toks, n, 2);
      if (PQresultStatus(res) == PGRES_TUPLES_OK && PQntuples(res) == 1 && PQnfields(res) == 1) {
        printf("LOCK %s %s\n", toks[1], PQgetisnull(res, 0, 0) ? "\\N" : PQgetvalue(res, 0, 0));
        PQclear(res);
      } else {
        const char *state = PQresultErrorField(res, PG_DIAG_SQLSTATE);
        printf("LOCK %s err %s -\n", toks[1], state ? state : "?????");
        PQclear(res);
        fail_op(conn, toks[1]);
        aborted = 1;
      }
    } else if (strcmp(d, "TX") == 0 && n == 3) {
      if (aborted) continue;
      exec_ok(conn, toks[2]);
      printf("TX %s ok\n", toks[1]);
    } else if (strcmp(d, "B") == 0 && n == 2) {
      exec_ok(session_b(conninfo, &b), toks[1]);
    } else if (strcmp(d, "QB") == 0 && n == 3) {
      print_cell(session_b(conninfo, &b), toks[1], toks[2]);
    } else if (strcmp(d, "QA") == 0 && n == 3) {
      print_cell(conn, toks[1], toks[2]);
    } else if (strcmp(d, "AFTER") == 0 && n == 2) {
      exec_ok(conn, toks[1]);
    } else if (strcmp(d, "END") == 0 && n == 1) {
      puts("END");
    } else {
      die("unknown --tx script line");
    }
  }
  fclose(f);
  if (b) PQfinish(b);
  PQfinish(conn);
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 4 && strcmp(argv[1], "--tx") == 0) return run_tx(argv[2], argv[3]);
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
      /* G2-24′: \N is an SQL NULL parameter (a keyset cursor in the NULL tail) */
      param_values[i] = strcmp(colon + 1, "\\N") == 0 ? NULL : param_value(param_types[i], colon + 1);
    }

    /* G2-24′: Q_ORDERED keeps the engine's row order (ordered queries compare as lists, not bags);
     * Q_EXPLAIN runs EXPLAIN (COSTS OFF) of the query instead, with the same typed parameters
     * (a custom plan: PG plans with the bound values), and prints the plan lines in order. */
    const char *sql0 = find_query(qname);
    int explain = getenv("Q_EXPLAIN") != NULL;
    char *xsql = malloc(strlen(sql0) + 32);
    if (!xsql) die("out of memory");
    snprintf(xsql, strlen(sql0) + 32, "%s%s", explain ? "EXPLAIN (COSTS OFF) " : "", sql0);
    const char *sql = xsql;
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
    free(xsql);

    if (nrows > 1 && !explain && !getenv("Q_ORDERED")) qsort(rows, (size_t)nrows, sizeof(char *), cmp_str_ptr);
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
