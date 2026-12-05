import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';

const PORT = Number(process.env.PORT || 3000);
const DOCS_DIR = path.join(process.cwd(), 'docs');

const ALLOWED_FILES = new Map([
  ['/', ['index.html', 'text/html; charset=utf-8']],
  ['/index.html', ['index.html', 'text/html; charset=utf-8']],
  ['/kernel.html', ['kernel.html', 'text/html; charset=utf-8']],
  ['/queries.html', ['queries.html', 'text/html; charset=utf-8']],
  ['/rollout.html', ['rollout.html', 'text/html; charset=utf-8']],
  ['/workers.html', ['workers.html', 'text/html; charset=utf-8']],
  ['/cegis.html', ['cegis.html', 'text/html; charset=utf-8']],
  ['/boundaries.html', ['boundaries.html', 'text/html; charset=utf-8']],
  ['/style.css', ['style.css', 'text/css; charset=utf-8']],
]);

const server = http.createServer((req, res) => {
  const pathname = new URL(req.url || '/', 'http://127.0.0.1').pathname;

  if (pathname === '/health') {
    res.writeHead(200, { 'content-type': 'application/json; charset=utf-8' });
    res.end(JSON.stringify({ ok: true }));
    return;
  }

  const entry = ALLOWED_FILES.get(pathname);
  if (!entry) {
    res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' });
    res.end('Not found');
    return;
  }

  const [filename, contentType] = entry;
  try {
    const body = fs.readFileSync(path.join(DOCS_DIR, filename));
    res.writeHead(200, { 'content-type': contentType });
    res.end(body);
  } catch (err) {
    res.writeHead(500, { 'content-type': 'text/plain; charset=utf-8' });
    res.end(String(err));
  }
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`Ledger projection docs listening on http://0.0.0.0:${PORT}`);
});
