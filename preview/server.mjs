import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';

const PORT = Number(process.env.PORT || 3000);
const DOCS_DIR = path.join(process.cwd(), 'docs');

const PAGES = [
  ['README.md',     'index.html',      'Start & Architecture'],
  ['kernel.md',     'kernel.html',     'Ledger Kernels (K-IR)'],
  ['queries.md',    'queries.html',    'Queries & Datalog (Q-IR)'],
  ['rollout.md',    'rollout.html',    'Rollout & Fenced Stores'],
  ['workers.md',    'workers.html',    'Workers, DST & Solo5'],
  ['cegis.md',      'cegis.html',      'CEGIS, Layout & Harnesses'],
  ['lynx.md',       'lynx.html',       'Lean 4 BEAM Proofs (Lynx)'],
  ['boundaries.md', 'boundaries.html', 'Proof Boundaries & TCB'],
];

function escapeHtml(s) {
  return s
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');
}

function slugify(s) {
  return s
    .replace(/`/g, '')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-+|-+$/g, '');
}

function rewriteMdHref(href) {
  if (href.startsWith('http://') || href.startsWith('https://') || href.startsWith('#')) {
    return href;
  }
  if (href.includes('#')) {
    const [target, anc] = href.split('#');
    return `${rewriteMdHref(target)}#${anc}`;
  }
  if (href === 'README.md') return 'index.html';
  if (href.endsWith('.md')) return `${href.slice(0, -3)}.html`;
  return href;
}

function renderInlineNoncode(s) {
  const esc = escapeHtml(s);
  const linked = esc.replace(
    /\[([^\]]+)\]\(([^)]+)\)/g,
    (_, label, href) => `<a href="${rewriteMdHref(href)}">${label}</a>`
  );
  const bolded = linked.replace(/\*\*([^*]+)\*\*/g, (_, body) => `<strong>${body}</strong>`);
  return bolded.replace(/\*([^*]+)\*/g, (_, body) => `<em>${body}</em>`);
}

function renderInline(s) {
  let rest = s;
  const acc = [];
  while (true) {
    const m = /`([^`]+)`/.exec(rest);
    if (!m) {
      acc.push(renderInlineNoncode(rest));
      return acc.join('');
    }
    acc.push(renderInlineNoncode(rest.slice(0, m.index)));
    acc.push(`<code>${escapeHtml(m[1])}</code>`);
    rest = rest.slice(m.index + m[0].length);
  }
}

function splitTableRow(line) {
  return line
    .trim()
    .replace(/^\|+|\|+$/g, '')
    .split('|')
    .map((c) => c.trim());
}

const tableSep = (line) => /^\|?[ \t:-]+\|/.test(line) && /---/.test(line);
const headingLine = (line) => /^(#{1,3}) +(.+)$/.exec(line);
const fenceStart = (line) => /^```(.*)$/.exec(line);
const ulItem = (line) => /^[*-] +(.+)$/.exec(line);
const olItem = (line) => /^[0-9]+\. +(.+)$/.exec(line);
const quoteLine = (line) => /^> ?(.*)$/.exec(line);
const hrLine = (line) => /^---+$/.test(line.trim());
const blankLine = (line) => line.trim() === '';

function renderMarkdown(text) {
  const lines = text.replaceAll('\r\n', '\n').replace(/^\n+|\n+$/g, '').split('\n');
  const n = lines.length;
  const toc = [];
  const blocks = [];

  let i = 0;
  while (i < n) {
    const ln = lines[i];
    if (blankLine(ln)) {
      i++;
    } else if (hrLine(ln)) {
      blocks.push('<hr>');
      i++;
    } else if (fenceStart(ln)) {
      const lang = fenceStart(ln)[1].trim();
      const cls = lang === '' ? '' : ` class="language-${escapeHtml(lang)}"`;
      const acc = [];
      let j = i + 1;
      while (j < n && !/^```\s*$/.test(lines[j])) {
        acc.push(lines[j]);
        j++;
      }
      blocks.push(`<pre><code${cls}>${escapeHtml(acc.join('\n'))}</code></pre>`);
      i = j < n ? j + 1 : j;
    } else if (headingLine(ln)) {
      const m = headingLine(ln);
      const lvl = m[1].length;
      const rawTitle = m[2].trim();
      const id = slugify(rawTitle);
      if (lvl === 2) toc.push([id, rawTitle]);
      blocks.push(
        lvl === 1
          ? `<h1>${renderInline(rawTitle)}</h1>`
          : `<h${lvl} id="${id}">${renderInline(rawTitle)}</h${lvl}>`
      );
      i++;
    } else if (quoteLine(ln)) {
      const acc = [];
      let j = i;
      while (j < n && quoteLine(lines[j])) {
        acc.push(quoteLine(lines[j])[1]);
        j++;
      }
      blocks.push(`<blockquote><p>${renderInline(acc.join(' '))}</p></blockquote>`);
      i = j;
    } else if (ln.includes('|') && i + 1 < n && tableSep(lines[i + 1])) {
      const headers = splitTableRow(ln);
      const rows = [];
      let j = i + 2;
      while (j < n && !blankLine(lines[j]) && lines[j].includes('|')) {
        rows.push(splitTableRow(lines[j]));
        j++;
      }
      const thead = `<thead><tr>${headers.map((h) => `<th>${renderInline(h)}</th>`).join('')}</tr></thead>`;
      const tbody = `<tbody>${rows.map((r) => `<tr>${r.map((c) => `<td>${renderInline(c)}</td>`).join('')}</tr>`).join('')}</tbody>`;
      blocks.push(`<div class="table-wrap"><table>${thead}${tbody}</table></div>`);
      i = j;
    } else if (ulItem(ln)) {
      const items = [];
      let j = i;
      while (j < n && ulItem(lines[j])) {
        items.push(`<li>${renderInline(ulItem(lines[j])[1])}</li>`);
        j++;
      }
      blocks.push(`<ul>\n${items.join('\n')}\n</ul>`);
      i = j;
    } else if (olItem(ln)) {
      const items = [];
      let j = i;
      while (j < n && olItem(lines[j])) {
        items.push(`<li>${renderInline(olItem(lines[j])[1])}</li>`);
        j++;
      }
      blocks.push(`<ol>\n${items.join('\n')}\n</ol>`);
      i = j;
    } else {
      const acc = [];
      let j = i;
      while (
        j < n &&
        !blankLine(lines[j]) &&
        !headingLine(lines[j]) &&
        !fenceStart(lines[j]) &&
        !ulItem(lines[j]) &&
        !olItem(lines[j]) &&
        !quoteLine(lines[j]) &&
        !hrLine(lines[j])
      ) {
        acc.push(lines[j].trim());
        j++;
      }
      blocks.push(`<p>${renderInline(acc.join(' '))}</p>`);
      i = j;
    }
  }
  return { body: blocks.join('\n\n'), toc };
}

function renderNav(currentHtml, currentToc) {
  return PAGES.map(([, html, title]) => {
    const active = html === currentHtml;
    const sub =
      active && currentToc.length > 0
        ? `\n      <ul class="toc-list">\n${currentToc
            .map(([id, label]) => `        <li><a href="#${id}">${renderInline(label)}</a></li>`)
            .join('\n')}\n      </ul>`
        : '';
    return `    <li class="nav-item"><a class="nav-link${active ? ' active' : ''}" href="${html}">${escapeHtml(title)}</a>${sub}</li>`;
  }).join('\n');
}

function renderPager(idx) {
  const prev = idx > 0 ? PAGES[idx - 1] : null;
  const next = idx + 1 < PAGES.length ? PAGES[idx + 1] : null;
  const p = prev ? `<a href="${prev[1]}">&larr; ${escapeHtml(prev[2])}</a>` : '';
  const n = next ? `<a href="${next[1]}">${escapeHtml(next[2])} &rarr;</a>` : '';
  return `<nav class="pager" aria-label="Page navigation"><span>${p}</span><span>${n}</span></nav>`;
}

function renderPage(idx) {
  const [mdFile, htmlName, title] = PAGES[idx];
  const mdText = fs.readFileSync(path.join(DOCS_DIR, mdFile), 'utf8');
  const { body, toc } = renderMarkdown(mdText);
  const nav = renderNav(htmlName, toc);
  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>${escapeHtml(title)} — Ledger projection</title>
  <link rel="stylesheet" href="style.css">
</head>
<body>
  <details class="mobile-nav">
    <summary>Ledger projection <span>Contents</span></summary>
    <ul class="nav-list">
${nav}
    </ul>
  </details>
  <div class="layout">
    <aside class="sidebar" aria-label="Guide navigation">
      <a class="brand" href="index.html">Ledger projection</a>
      <p class="brand-sub">Technical guide</p>
      <ul class="nav-list">
${nav}
      </ul>
    </aside>
    <main class="content">
${body}
${renderPager(idx)}
      <p class="colophon">Ledger projection — Rosette, Maude, Lean 4 (Lynx), C99, Erlang/OTP, PostgreSQL &amp; SQLite.</p>
    </main>
  </div>
</body>
</html>
`;
}

const ROUTE_TO_INDEX = new Map([['/', 0]]);
PAGES.forEach(([mdFile, htmlName], idx) => {
  ROUTE_TO_INDEX.set(`/${htmlName}`, idx);
  ROUTE_TO_INDEX.set(`/${mdFile}`, idx);
});

const server = http.createServer((req, res) => {
  const pathname = new URL(req.url || '/', 'http://127.0.0.1').pathname;

  if (pathname === '/health') {
    res.writeHead(200, { 'content-type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({ ok: true }));
    return;
  }

  if (pathname === '/style.css') {
    res.writeHead(200, { 'content-type': 'text/css; charset=utf-8' });
    res.end(fs.readFileSync(path.join(DOCS_DIR, 'style.css')));
    return;
  }

  const idx = ROUTE_TO_INDEX.get(pathname);
  if (idx === undefined) {
    res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' });
    res.end('Not found');
    return;
  }

  try {
    const html = renderPage(idx);
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
    res.end(html);
  } catch (err) {
    res.writeHead(500, { 'content-type': 'text/plain; charset=utf-8' });
    res.end(String(err));
  }
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`Ledger projection docs listening on http://0.0.0.0:${PORT}`);
});
