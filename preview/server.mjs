import http from 'node:http';
import fs from 'node:fs';
import path from 'node:path';

const PORT = Number(process.env.PORT || 3000);
const ROOT = process.cwd();

function readJson(rel) {
  return JSON.parse(fs.readFileSync(path.join(ROOT, rel), 'utf8'));
}

function escapeHtml(s) {
  return String(s)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');
}

function renderPage() {
  const schema = readJson('specs/q-schema.json');
  const queries = readJson('specs/queries.json');
  const ledger = readJson('specs/ledger.json');

  const tablesHtml = schema.tables
    .map(
      (t) => `
      <div class="card">
        <h3>${escapeHtml(t.name)}</h3>
        <table>
          <thead><tr><th>Column</th><th>Type</th><th>Constraints / Tags</th></tr></thead>
          <tbody>
            ${t.columns
              .map((c) => {
                const flags = ['NOT NULL'];
                if (c.primary_key) flags.push('PK');
                if (c.check) {
                  for (const [k, v] of Object.entries(c.check)) {
                    const op = { min: '>=', max: '<=', gt: '>', lt: '<' }[k] || k;
                    flags.push(`CHECK (${c.name} ${op} ${v})`);
                  }
                }
                if (c.tags) flags.push(...c.tags.map((tg) => `[${tg}]`));
                return `<tr><td><code>${escapeHtml(c.name)}</code></td><td><code>${escapeHtml(c.type)}</code></td><td>${escapeHtml(flags.join(' · '))}</td></tr>`;
              })
              .join('')}
          </tbody>
        </table>
      </div>`
    )
    .join('');

  const queriesHtml = queries.queries
    .map(
      (q) => `
      <div class="card">
        <div class="row">
          <h3><code>${escapeHtml(q.name)}</code></h3>
          <span class="meta">scope: ${escapeHtml(q.scope)} · kind: ${escapeHtml(q.kind || 'rel')}${q.opt ? ' · Cosette opt verified' : ''}</span>
        </div>
        <p class="params">params: <code>${escapeHtml(
          q.params.length ? q.params.map(([n, t]) => `${n}: ${t}`).join(', ') : 'none'
        )}</code></p>
        <pre>${escapeHtml(JSON.stringify(q.kind === 'datalog' ? { rules: q.rules, goal: q.goal } : { spec: q.spec, ...(q.opt ? { opt: q.opt } : {}) }, null, 2))}</pre>
      </div>`
    )
    .join('');

  return `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>spec-fut — Verified Ledger & Q-IR Inspector</title>
  <style>
    :root { color-scheme: dark; }
    * { box-sizing: border-box; }
    body { margin: 0; font-family: ui-sans-serif, system-ui, -apple-system, sans-serif; background: #0c0e12; color: #e5e7eb; line-height: 1.5; }
    header { border-bottom: 1px solid #1f2430; padding: 20px 28px; background: #11141b; }
    header h1 { margin: 0 0 4px; font-size: 20px; font-weight: 600; letter-spacing: -0.01em; }
    header p { margin: 0; color: #9ca3af; font-size: 14px; }
    main { max-width: 1120px; margin: 0 auto; padding: 24px 28px 64px; }
    h2 { font-size: 14px; text-transform: uppercase; letter-spacing: 0.08em; color: #9ca3af; margin: 28px 0 12px; }
    .grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(320px, 1fr)); gap: 14px; }
    .stack { display: flex; flex-direction: column; gap: 14px; }
    .card { background: #141821; border: 1px solid #222836; border-radius: 6px; padding: 16px; }
    .card h3 { margin: 0 0 10px; font-size: 15px; color: #f3f4f6; }
    .row { display: flex; justify-content: space-between; align-items: baseline; gap: 12px; flex-wrap: wrap; }
    .meta { font-size: 12px; color: #93c5fd; font-family: ui-monospace, monospace; }
    .params { margin: 4px 0 10px; font-size: 13px; color: #9ca3af; }
    table { width: 100%; border-collapse: collapse; font-size: 13px; }
    th, td { text-align: left; padding: 6px 8px; border-top: 1px solid #222836; }
    th { color: #9ca3af; font-weight: 500; border-top: none; }
    code { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 12.5px; color: #d1d5db; }
    pre { margin: 0; padding: 12px; background: #0c0e12; border: 1px solid #1f2430; border-radius: 4px; overflow-x: auto; font-size: 12px; color: #cbd5e1; }
    .cmds { display: grid; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); gap: 10px; }
    .cmd { background: #141821; border: 1px solid #222836; border-radius: 6px; padding: 10px 12px; font-family: ui-monospace, monospace; font-size: 12.5px; color: #a7f3d0; }
  </style>
</head>
<body>
  <header>
    <h1>spec-fut · Verified Ledger &amp; Q-IR Workspace</h1>
    <p>Multi-account K-IR (${ledger.accounts} accounts, ${ledger.transitions.length} transitions) + Cosette-style Q-IR (${schema.tables.length} tables, ${queries.queries.length} verified queries)</p>
  </header>
  <main>
    <h2>Offline Qualification Commands</h2>
    <div class="cmds">
      <div class="cmd">sh checks/check-query.sh</div>
      <div class="cmd">sh checks/check-postgres.sh</div>
      <div class="cmd">./check.sh</div>
      <div class="cmd">nix flake check --offline</div>
      <div class="cmd">nix build --offline .#queries</div>
      <div class="cmd">racket compiler/cegis.rkt --query --proposer mock ...</div>
    </div>

    <h2>Q-IR Schema Catalog (specs/q-schema.json)</h2>
    <div class="grid">${tablesHtml}</div>

    <h2>Verified Relational &amp; Datalog RBAC Queries (specs/queries.json)</h2>
    <div class="stack">${queriesHtml}</div>
  </main>
</body>
</html>`;
}

const server = http.createServer((req, res) => {
  if (req.url === '/health') {
    res.writeHead(200, { 'content-type': 'application/json' });
    res.end(JSON.stringify({ ok: true }));
    return;
  }
  try {
    const html = renderPage();
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
    res.end(html);
  } catch (err) {
    res.writeHead(500, { 'content-type': 'text/plain; charset=utf-8' });
    res.end(String(err));
  }
});

server.listen(PORT, '0.0.0.0', () => {
  console.log(`spec-fut inspector listening on http://0.0.0.0:${PORT}`);
});
