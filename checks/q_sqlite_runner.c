#include <sqlite3.h>
#include <stdint.h>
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
  fprintf(stderr, "q_sqlite_runner: %s\n", msg);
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
  if (!f) die("cannot open queries_sqlite.sql");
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
  fprintf(stderr, "q_sqlite_runner: query not found: %s\n", name);
  exit(1);
}

static int cmp_str_ptr(const void *a, const void *b) {
  const char *const *sa = (const char *const *)a;
  const char *const *sb = (const char *const *)b;
  return strcmp(*sa, *sb);
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: %s <db-path> <queries_sqlite.sql> <plan-file>\n", argv[0]);
    return 2;
  }
  load_queries(argv[2]);

  sqlite3 *db = NULL;
  if (sqlite3_open(argv[1], &db) != SQLITE_OK) {
    fprintf(stderr, "sqlite3_open failed: %s\n", db ? sqlite3_errmsg(db) : "oom");
    return 1;
  }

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
    if (ntoks != 3 + nparams) die("plan parameter count mismatch");

    const char *sql = find_query(qname);
    sqlite3_stmt *stmt = NULL;
    if (sqlite3_prepare_v2(db, sql, -1, &stmt, NULL) != SQLITE_OK) {
      fprintf(stderr, "prepare failed for %s: %s\nSQL:\n%s\n", qname, sqlite3_errmsg(db), sql);
      return 1;
    }

    for (int i = 0; i < nparams; i++) {
      const char *spec = toks[3 + i];
      const char *colon = strchr(spec, ':');
      if (!colon) die("malformed param spec");
      const char *val = colon + 1;
      int rc = SQLITE_OK;
      if (strcmp(val, "\\N") == 0) { /* G2-24′: \N is an SQL NULL parameter */
        rc = sqlite3_bind_null(stmt, i + 1);
      } else if (strncmp(spec, "int:", 4) == 0 || strncmp(spec, "bool:", 5) == 0) {
        rc = sqlite3_bind_int64(stmt, i + 1, strtoll(val, NULL, 10));
      } else if (strncmp(spec, "text:", 5) == 0) {
        rc = sqlite3_bind_text(stmt, i + 1, val, -1, SQLITE_TRANSIENT);
      } else {
        die("unsupported param type");
      }
      if (rc != SQLITE_OK) {
        fprintf(stderr, "bind failed for %s param %d: %s\n", qname, i + 1, sqlite3_errmsg(db));
        return 1;
      }
    }

    char **rows = NULL;
    size_t nrows = 0, rcap = 0;
    int rc;
    while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
      int ncols = sqlite3_column_count(stmt);
      size_t bcap = 256, blen = 0;
      char *rbuf = malloc(bcap);
      if (!rbuf) die("out of memory");
      rbuf[0] = '\0';
      for (int c = 0; c < ncols; c++) {
        /* G2-20: SQL NULL prints as \N (q-oracle.rkt prints the same), never as "". */
        int is_null = sqlite3_column_type(stmt, c) == SQLITE_NULL; /* before any conversion */
        const unsigned char *txt = sqlite3_column_text(stmt, c);
        const char *s = is_null ? "\\N" : (txt ? (const char *)txt : "");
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
      if (nrows == rcap) {
        rcap = rcap ? rcap * 2 : 16;
        rows = realloc(rows, rcap * sizeof(char *));
        if (!rows) die("out of memory");
      }
      rows[nrows++] = rbuf;
    }
    if (rc != SQLITE_DONE) {
      fprintf(stderr, "step failed for %s: %s\n", qname, sqlite3_errmsg(db));
      return 1;
    }
    sqlite3_finalize(stmt);

    /* G2-24′: Q_ORDERED keeps the engine's row order (ordered queries compare as lists) */
    if (nrows > 1 && !getenv("Q_ORDERED")) qsort(rows, nrows, sizeof(char *), cmp_str_ptr);
    printf("CASE %s %s\n", qname, label);
    for (size_t i = 0; i < nrows; i++) {
      puts(rows[i]);
      free(rows[i]);
    }
    puts("END");
    free(rows);
  }

  fclose(pf);
  sqlite3_close(db);
  for (int i = 0; i < nqueries; i++) free(queries[i].sql);
  return 0;
}
