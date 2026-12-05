import { chromium } from 'playwright';
import { readFile } from 'node:fs/promises';
const [specPath = 'checkout.json', cssPath = 'result/checkout.css'] = process.argv.slice(2);
const spec = JSON.parse(await readFile(specPath, 'utf8'));
const css = await readFile(cssPath, 'utf8');
const browser = await chromium.launch({headless: true});
try {
  const page = await browser.newPage();
  await page.setContent('<style>body { margin: 0 }</style><div class="checkout"><button>Cancel</button><button>Pay</button></div>');
  await page.addStyleTag({content: css});
  for (let width = spec.minViewport; width <= spec.maxViewport; width++) {
    await page.setViewportSize({width, height: 600});
    const valid = await page.locator('.checkout').evaluate(container => {
      const outer = container.getBoundingClientRect();
      const buttons = [...container.querySelectorAll('button')];
      const boxes = buttons.map(button => button.getBoundingClientRect());
      return getComputedStyle(container).boxSizing === 'border-box' &&
        container.scrollWidth <= container.clientWidth &&
        buttons.every((button, i) => getComputedStyle(button).boxSizing === 'border-box' &&
          boxes[i].height >= 44 && boxes[i].left >= outer.left && boxes[i].right <= outer.right) &&
        boxes[0].right <= boxes[1].left;
    });
    if (!valid) throw new Error(`Layout invariant failed at ${width}px`);
  }
  console.log('PASS browser viewport sweep');
} finally {
  await browser.close();
}
