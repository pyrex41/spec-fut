#lang racket
(require racket/file
         racket/list
         racket/match
         racket/path
         racket/runtime-path
         racket/set
         racket/string)

(provide build-docs verify-docs-links pages)

(define-runtime-path docs-dir ".")
(define-runtime-path css-file "style.css")

(define pages
  '(("README.md"     "index.html"      "Start & Architecture")
    ("kernel.md"     "kernel.html"     "Ledger Kernels (K-IR)")
    ("queries.md"    "queries.html"    "Queries & Datalog (Q-IR)")
    ("rollout.md"    "rollout.html"    "Rollout & Fenced Stores")
    ("workers.md"    "workers.html"    "Workers, DST & Solo5")
    ("cegis.md"      "cegis.html"      "CEGIS, Layout & Harnesses")
    ("lynx.md"       "lynx.html"       "Lean 4 BEAM Proofs (Lynx)")
    ("boundaries.md" "boundaries.html" "Proof Boundaries & TCB")))

(define (escape-html s)
  (string-replace
   (string-replace
    (string-replace
     (string-replace s "&" "&amp;")
     "<" "&lt;")
    ">" "&gt;")
   "\"" "&quot;"))

(define (slugify s)
  (define lowered (string-downcase (regexp-replace* #px"`" s "")))
  (define cleaned (regexp-replace* #px"[^a-z0-9]+" lowered "-"))
  (string-trim cleaned "-"))

(define (rewrite-md-href href)
  (cond
    [(or (string-prefix? href "http://")
         (string-prefix? href "https://")
         (string-prefix? href "#"))
     href]
    [(string-contains? href "#")
     (match-define (list target anc) (string-split href "#"))
     (format "~a#~a" (rewrite-md-href target) anc)]
    [(equal? href "README.md") "index.html"]
    [(string-suffix? href ".md")
     (string-append (substring href 0 (- (string-length href) 3)) ".html")]
    [else href]))

(define (render-inline-noncode s)
  (let* ([esc (escape-html s)]
         ;; Markdown links [label](href), rewriting relative .md links to .html
         [linked
          (regexp-replace*
           #px"\\[([^\\]]+)\\]\\(([^\\)]+)\\)"
           esc
           (lambda (_ label href)
             (format "<a href=\"~a\">~a</a>" (rewrite-md-href href) label)))]
         ;; Bold **text**
         [bolded
          (regexp-replace*
           #px"\\*\\*([^*]+)\\*\\*"
           linked
           (lambda (_ body) (format "<strong>~a</strong>" body)))]
         ;; Italic *text*
         [italicized
          (regexp-replace*
           #px"\\*([^*]+)\\*"
           bolded
           (lambda (_ body) (format "<em>~a</em>" body)))])
    italicized))

(define (render-inline s)
  ;; Split on inline code spans `...` so code contents are never parsed as emphasis/links.
  (let loop ([rest s] [acc '()])
    (define m (regexp-match-positions #px"`([^`]+)`" rest))
    (if (not m)
        (apply string-append (reverse (cons (render-inline-noncode rest) acc)))
        (let* ([whole (first m)]
               [inner (second m)]
               [before (substring rest 0 (car whole))]
               [code (substring rest (car inner) (cdr inner))]
               [after (substring rest (cdr whole))])
          (loop after
                (cons (format "<code>~a</code>" (escape-html code))
                      (cons (render-inline-noncode before) acc)))))))

(define (split-table-row line)
  (define trimmed (string-trim (string-trim line) "|"))
  (map string-trim (string-split trimmed "|")))

(define (table-sep? line)
  (and (regexp-match? #px"^\\|?[ \\t:-]+\\|" line)
       (regexp-match? #px"---" line)))

(define (heading-line? line) (regexp-match #px"^(#{1,3}) +(.+)$" line))
(define (fence-start? line) (regexp-match #px"^```(.*)$" line))
(define (ul-item? line) (regexp-match #px"^[*-] +(.+)$" line))
(define (ol-item? line) (regexp-match #px"^[0-9]+\\. +(.+)$" line))
(define (quote-line? line) (regexp-match #px"^> ?(.*)$" line))
(define (hr-line? line) (regexp-match? #px"^---+$" (string-trim line)))
(define (blank-line? line) (string=? (string-trim line) ""))

;; Parse markdown lines into (values html-body h2-toc-list all-anchors-set)
(define (render-markdown text)
  (define lines (string-split (string-replace text "\r\n" "\n") "\n"))
  (define n (length lines))
  (define (line-at i) (list-ref lines i))
  (define toc '())
  (define anchors (mutable-set))
  (define blocks '())

  (let loop ([i 0])
    (when (< i n)
      (define ln (line-at i))
      (cond
        [(blank-line? ln) (loop (add1 i))]
        [(hr-line? ln)
         (set! blocks (cons "<hr>" blocks))
         (loop (add1 i))]
        [(fence-start? ln)
         => (lambda (m)
              (define lang (string-trim (second m)))
              (define cls (if (string=? lang "") "" (format " class=\"language-~a\"" (escape-html lang))))
              (let fl ([j (add1 i)] [acc '()])
                (cond
                  [(>= j n)
                   (set! blocks (cons (format "<pre><code~a>~a</code></pre>"
                                              cls (escape-html (string-join (reverse acc) "\n")))
                                      blocks))
                   (loop j)]
                  [(regexp-match? #px"^```\\s*$" (line-at j))
                   (set! blocks (cons (format "<pre><code~a>~a</code></pre>"
                                              cls (escape-html (string-join (reverse acc) "\n")))
                                      blocks))
                   (loop (add1 j))]
                  [else (fl (add1 j) (cons (line-at j) acc))])))]
        [(heading-line? ln)
         => (lambda (m)
              (define lvl (string-length (second m)))
              (define raw-title (string-trim (third m)))
              (define id (slugify raw-title))
              (when (>= lvl 2)
                (set-add! anchors id))
              (when (= lvl 2)
                (set! toc (cons (cons id raw-title) toc)))
              (if (= lvl 1)
                  (set! blocks (cons (format "<h1>~a</h1>" (render-inline raw-title)) blocks))
                  (set! blocks (cons (format "<h~a id=\"~a\">~a</h~a>" lvl id (render-inline raw-title) lvl) blocks)))
              (loop (add1 i)))]
        [(quote-line? ln)
         (let ql ([j i] [acc '()])
           (define qm (and (< j n) (quote-line? (line-at j))))
           (if qm
               (ql (add1 j) (cons (second qm) acc))
               (begin
                 (set! blocks (cons (format "<blockquote><p>~a</p></blockquote>"
                                            (render-inline (string-join (reverse acc) " ")))
                                    blocks))
                 (loop j))))]
        [(and (string-contains? ln "|") (< (add1 i) n) (table-sep? (line-at (add1 i))))
         (define headers (split-table-row ln))
         (let tl ([j (+ i 2)] [rows '()])
           (if (and (< j n) (not (blank-line? (line-at j))) (string-contains? (line-at j) "|"))
               (tl (add1 j) (cons (split-table-row (line-at j)) rows))
               (let* ([thead (format "<thead><tr>~a</tr></thead>"
                                     (apply string-append
                                            (for/list ([h headers])
                                              (format "<th>~a</th>" (render-inline h)))))]
                      [tbody (format "<tbody>~a</tbody>"
                                     (apply string-append
                                            (for/list ([r (reverse rows)])
                                              (format "<tr>~a</tr>"
                                                      (apply string-append
                                                             (for/list ([c r])
                                                               (format "<td>~a</td>" (render-inline c))))))))])
                 (set! blocks (cons (format "<div class=\"table-wrap\"><table>~a~a</table></div>" thead tbody) blocks))
                 (loop j))))]
        [(ul-item? ln)
         (let ll ([j i] [items '()])
           (define um (and (< j n) (ul-item? (line-at j))))
           (if um
               (ll (add1 j) (cons (format "<li>~a</li>" (render-inline (second um))) items))
               (begin
                 (set! blocks (cons (format "<ul>\n~a\n</ul>" (string-join (reverse items) "\n")) blocks))
                 (loop j))))]
        [(ol-item? ln)
         (let ll ([j i] [items '()])
           (define om (and (< j n) (ol-item? (line-at j))))
           (if om
               (ll (add1 j) (cons (format "<li>~a</li>" (render-inline (second om))) items))
               (begin
                 (set! blocks (cons (format "<ol>\n~a\n</ol>" (string-join (reverse items) "\n")) blocks))
                 (loop j))))]
        [else
         (let pl ([j i] [acc '()])
           (if (and (< j n)
                    (not (blank-line? (line-at j)))
                    (not (heading-line? (line-at j)))
                    (not (fence-start? (line-at j)))
                    (not (ul-item? (line-at j)))
                    (not (ol-item? (line-at j)))
                    (not (quote-line? (line-at j)))
                    (not (hr-line? (line-at j))))
               (pl (add1 j) (cons (string-trim (line-at j)) acc))
               (begin
                 (set! blocks (cons (format "<p>~a</p>" (render-inline (string-join (reverse acc) " "))) blocks))
                 (loop j))))])))
  (values (string-join (reverse blocks) "\n\n")
          (reverse toc)
          (for/set ([a (in-set anchors)]) a)))

(define (render-nav current-html current-toc)
  (string-join
   (for/list ([p pages])
     (match-define (list _ html title) p)
     (define active? (equal? html current-html))
     (define sub
       (if (and active? (pair? current-toc))
           (format "\n      <ul class=\"toc-list\">\n~a\n      </ul>"
                   (string-join
                    (for/list ([entry current-toc])
                      (format "        <li><a href=\"#~a\">~a</a></li>"
                              (car entry) (render-inline (cdr entry))))
                    "\n"))
           ""))
     (format "    <li class=\"nav-item\"><a class=\"nav-link~a\" href=\"~a\">~a</a>~a</li>"
             (if active? " active" "")
             html
             (escape-html title)
             sub))
   "\n"))

(define (render-pager idx)
  (define prev (and (> idx 0) (list-ref pages (sub1 idx))))
  (define next (and (< (add1 idx) (length pages)) (list-ref pages (add1 idx))))
  (format "<nav class=\"pager\" aria-label=\"Page navigation\"><span>~a</span><span>~a</span></nav>"
          (if prev (format "<a href=\"~a\">&larr; ~a</a>" (second prev) (escape-html (third prev))) "")
          (if next (format "<a href=\"~a\">~a &rarr;</a>" (second next) (escape-html (third next))) "")))

(define (render-page idx title html-name body toc)
  (define nav (render-nav html-name toc))
  (format "<!DOCTYPE html>
<html lang=\"en\">
<head>
  <meta charset=\"utf-8\">
  <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">
  <title>~a — Ledger projection</title>
  <link rel=\"stylesheet\" href=\"style.css\">
</head>
<body>
  <details class=\"mobile-nav\">
    <summary>Ledger projection <span>Contents</span></summary>
    <ul class=\"nav-list\">
~a
    </ul>
  </details>
  <div class=\"layout\">
    <aside class=\"sidebar\" aria-label=\"Guide navigation\">
      <a class=\"brand\" href=\"index.html\">Ledger projection</a>
      <p class=\"brand-sub\">Technical guide</p>
      <ul class=\"nav-list\">
~a
      </ul>
    </aside>
    <main class=\"content\">
~a
~a
      <p class=\"colophon\">Ledger projection — Rosette, Maude, Lean 4 (Lynx), C99, Erlang/OTP, PostgreSQL &amp; SQLite.</p>
    </main>
  </div>
</body>
</html>
"
          (escape-html title) nav nav body (render-pager idx)))

(define (verify-docs-links html-map anchors-map)
  (for ([(page-name html) (in-hash html-map)])
    (for ([m (regexp-match* #px"href=\"([^\"]+)\"" html #:match-select second)])
      (unless (or (string-prefix? m "http://")
                  (string-prefix? m "https://")
                  (equal? m "style.css"))
        (cond
          [(string-prefix? m "#")
           (define anc (substring m 1))
           (unless (set-member? (hash-ref anchors-map page-name) anc)
             (error 'docs "broken anchor ~a in ~a" m page-name))]
          [(string-contains? m "#")
           (match-define (list target anc) (string-split m "#"))
           (unless (hash-has-key? anchors-map target)
             (error 'docs "broken page link ~a in ~a" m page-name))
           (unless (set-member? (hash-ref anchors-map target) anc)
             (error 'docs "broken anchor ~a in ~a" m page-name))]
          [else
           (unless (hash-has-key? anchors-map m)
             (error 'docs "broken page link ~a in ~a" m page-name))])))))

(define (build-docs [out-dir (build-path docs-dir "_site")])
  (make-directory* out-dir)
  (define html-map (make-hash))
  (define anchors-map (make-hash))
  (for ([p pages] [idx (in-naturals)])
    (match-define (list md-file html-name title) p)
    (define md-text (file->string (build-path docs-dir md-file)))
    (define-values (body toc anchors) (render-markdown md-text))
    (define full (render-page idx title html-name body toc))
    (hash-set! html-map html-name full)
    (hash-set! anchors-map html-name anchors))
  (verify-docs-links html-map anchors-map)
  (for ([(html-name full) (in-hash html-map)])
    (display-to-file full (build-path out-dir html-name) #:exists 'replace))
  (define dst-css (build-path out-dir "style.css"))
  (unless (equal? (simple-form-path css-file) (simple-form-path dst-css))
    (copy-file css-file dst-css #t))
  (hash-count html-map))

(module+ main
  (define out-dir
    (match (vector->list (current-command-line-arguments))
      ['() (build-path docs-dir "_site")]
      [(list dir) dir]
      [other (error 'docs "usage: build.rkt [out-dir], got ~s" other)]))
  (define count (build-docs out-dir))
  (printf "built ~a documentation pages in ~a\n" count out-dir))
