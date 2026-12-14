// Compare the Agda editor with Monaco in the same benchmark page, under
// Playwright's Chromium (decision 1362).
//
//   pnpm --dir apps/website build
//   pnpm --dir apps/website preview --port 4173 --base /agda-oxide/ &
//   node .x/bench/editor/browser_bench.mjs http://127.0.0.1:4173/agda-oxide/
//
// Each editor loads in a fresh page per input. Latencies run from the
// event's timestamp, or from the call, to a message posted from the next
// animation frame, which runs after that frame is painted.
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const repository = fileURLToPath(new URL("../../../", import.meta.url));
const require = createRequire(`${repository}apps/website/package.json`);
const { chromium } = require("@playwright/test");

const base = process.argv[2] ?? "http://127.0.0.1:4173/agda-oxide/";
const synthetic = (lines, line) => line.repeat(lines);
const inputs = [
  ["unify.agda", readFileSync(`${repository}agda-oxide/semantics/core/unify.agda`, "utf8")],
  ["eval.agda", readFileSync(`${repository}agda-oxide/semantics/core/eval.agda`, "utf8")],
  [
    "10 MB",
    synthetic(163_935, "  foo : ∀ {A : Set} → List A → ℕ -- a line of Agda-like text\n"),
  ],
  ["1M lines", synthetic(1_000_000, "x\n")],
];
const keystrokes = 60;
const scrollSteps = 60;

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];
const p95 = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length * 0.95)];

// In the page: resolve with the time from the next keydown to the frame
// after it.
const armKeystroke = () => {
  globalThis.latency = new Promise((resolve) => {
    addEventListener(
      "keydown",
      (event) => {
        const start = event.timeStamp;
        requestAnimationFrame(() => {
          const channel = new MessageChannel();
          channel.port1.onmessage = () => resolve(performance.now() - start);
          channel.port2.postMessage(0);
        });
      },
      { once: true, capture: true },
    );
  });
};
const painted = () =>
  new Promise((resolve) =>
    requestAnimationFrame(() => {
      const channel = new MessageChannel();
      channel.port1.onmessage = resolve;
      channel.port2.postMessage(0);
    }),
  );

async function heap(cdp) {
  await cdp.send("HeapProfiler.collectGarbage");
  const { usedSize } = await cdp.send("Runtime.getHeapUsage");
  return usedSize / 1e6;
}

async function measure(browser, editor, name, text) {
  const page = await browser.newPage({ viewport: { width: 1000, height: 700 } });
  const cdp = await page.context().newCDPSession(page);
  await page.goto(`${base}editor/bench.html?editor=${editor}`);
  await page.waitForFunction(() => globalThis.bench);
  const before = await heap(cdp);
  const open = await page.evaluate(
    async ([text, painted]) => {
      const start = performance.now();
      globalThis.bench.open(text);
      await new Function(`return (${painted})()`)();
      return performance.now() - start;
    },
    [text, painted.toString()],
  );
  const retained = (await heap(cdp)) - before;
  const lines = text.split("\n").length;
  await page.evaluate((line) => {
    globalThis.bench.focus();
    globalThis.bench.cursorAt(line);
  }, Math.floor(lines / 2));
  const typing = [];
  for (let k = 0; k < keystrokes; k++) {
    await page.evaluate(armKeystroke);
    await page.keyboard.press("x");
    typing.push(await page.evaluate(() => globalThis.latency));
  }
  const scrolling = await page.evaluate(
    async ([steps, painted]) => {
      const wait = new Function(`return (${painted})()`);
      const times = [];
      for (let k = 0; k < steps; k++) {
        const start = performance.now();
        globalThis.bench.scrollBy(640);
        await wait();
        times.push(performance.now() - start);
      }
      return times;
    },
    [scrollSteps, painted.toString()],
  );
  const paste = await page.evaluate(
    async ([text, painted]) => {
      const start = performance.now();
      globalThis.bench.paste(text);
      await new Function(`return (${painted})()`)();
      return performance.now() - start;
    },
    [text.slice(0, 100_000), painted.toString()],
  );
  await page.evaluate(() => globalThis.bench.cursorsAtLineStarts(10_000));
  const cursors = [];
  for (let k = 0; k < 5; k++) {
    await page.evaluate(armKeystroke);
    await page.keyboard.press("y");
    cursors.push(await page.evaluate(() => globalThis.latency));
  }
  const edited = (await heap(cdp)) - before;
  await page.close();
  return {
    name,
    editor,
    open,
    typing: [median(typing), p95(typing)],
    scrolling: [median(scrolling), p95(scrolling)],
    paste,
    cursors: median(cursors),
    retained,
    edited,
  };
}

const browser = await chromium.launch();
const version = browser.version();
const rows = [];
for (const [name, text] of inputs) {
  for (const editor of ["agda", "monaco"]) rows.push(await measure(browser, editor, name, text));
}
await browser.close();

const ms = (x) => x.toFixed(1);
console.log(`Chromium ${version}, ${keystrokes} keystrokes and ${scrollSteps} scroll steps per run.\n`);
console.log(
  "| Input | Editor | Open | Keystroke median / p95 | Scroll step median / p95 | 100 KB paste | Keystroke at 10,000 cursors | Heap after open | Heap after edits |",
);
console.log("| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |");
for (const r of rows) {
  console.log(
    `| ${r.name} | ${r.editor === "agda" ? "Agda" : "Monaco"} | ${ms(r.open)} ms | ${ms(r.typing[0])} / ${ms(r.typing[1])} ms | ${ms(r.scrolling[0])} / ${ms(r.scrolling[1])} ms | ${ms(r.paste)} ms | ${ms(r.cursors)} ms | ${ms(r.retained)} MB | ${ms(r.edited)} MB |`,
  );
}
