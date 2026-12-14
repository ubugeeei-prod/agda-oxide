// Measure the compiled ag2o-editor rope on the operations of decision 1362.
//
//   ag2o build --target js --include lib/agda/prelude --include lib/agda/editor \
//     --export of-string --export of-strings --export replace --export line-start \
//     --export line-of --export segments --export size --export breaks --export height \
//     -o _build/editor_rope.mjs lib/agda/editor/editor/rope.agda
//   node --expose-gc --stack-size=4000 .x/bench/editor/core_bench.mjs \
//     _build/editor_rope.mjs agda-oxide/semantics/core/unify.agda synthetic:10000000:long
//
// A `synthetic:UNITS:long` input repeats a 63-unit line of Agda-like text;
// `synthetic:UNITS:short` repeats "x\n". Every load is compared with the
// source text, so a wrong rope fails the run.
import { readFileSync } from "node:fs";
import { resolve } from "node:path";

const [modulePath, ...inputs] = process.argv.slice(2);
const rope = await import(resolve(modulePath));
const { of_string, of_strings, replace, line_start, line_of, segments, size, breaks, height } = rope;

// The host's chunking contract: at most 1024 code units and 64 lines, cut
// after a line feed where possible and never inside a surrogate pair.
const maxUnits = 1024;
const maxLines = 64;
function chunks(text) {
  const out = [];
  let i = 0;
  while (i < text.length) {
    let j = Math.min(text.length, i + maxUnits);
    let k = i;
    let lines = 0;
    while (lines < maxLines) {
      const feed = text.indexOf("\n", k);
      if (feed < 0 || feed >= j) break;
      k = feed + 1;
      lines++;
    }
    if (lines === maxLines) j = k;
    else if (j < text.length) {
      const feed = text.lastIndexOf("\n", j - 1);
      if (feed >= i) j = feed + 1;
    }
    if (j < text.length && (text.charCodeAt(j - 1) & 0xfc00) === 0xd800) j--;
    out.push(text.slice(i, j));
    i = j;
  }
  return out;
}

const list = (items) => {
  let l = { tag: 0 };
  for (let i = items.length - 1; i >= 0; i--) l = { tag: 1, f0: items[i], f1: l };
  return l;
};
function read(segs) {
  let out = "";
  for (let l = segs; l.tag === 1; l = l.f1) {
    out += l.f0.source.slice(Number(l.f0.from), Number(l.f0.to));
  }
  return out;
}
let seed = 1;
const random = (n) => {
  seed = (seed * 1103515245 + 12345) % 2147483648;
  return seed % n;
};
const synthetic = (units, kind) => {
  const line =
    kind === "short" ? "x\n" : "  foo : ∀ {A : Set} → List A → ℕ -- a line of Agda-like text\n";
  return line.repeat(Math.ceil(units / line.length)).slice(0, units);
};
const rows = [];
function time(input, operation, count, run) {
  const start = performance.now();
  run();
  const ms = performance.now() - start;
  rows.push({ input, operation, count, ms, perOp: (ms * 1000) / count });
}

for (const input of inputs) {
  const [kind, units, shape] = input.split(":");
  const text = kind === "synthetic" ? synthetic(Number(units), shape) : readFileSync(input, "utf8");
  const name = kind === "synthetic" ? input : input.split("/").pop();
  const parts = chunks(text);
  globalThis.gc?.();
  const before = process.memoryUsage().heapUsed;
  let r;
  time(name, "load", 1, () => {
    r = of_strings(list(parts));
  });
  globalThis.gc?.();
  const retained = (process.memoryUsage().heapUsed - before) / 1e6;
  if (read(segments(0n, size(r), r)) !== text) throw new Error(`${name}: the rope differs`);
  time(name, "insert one unit", 10000, () => {
    for (let k = 0; k < 10000; k++) {
      r = replace(BigInt(random(Number(size(r)) + 1)), 0n, of_string("x"), r).fst;
    }
  });
  const lines = Number(breaks(r)) + 1;
  time(name, "line-start", 100000, () => {
    for (let k = 0; k < 100000; k++) line_start(BigInt(random(lines)), r);
  });
  time(name, "line-of", 100000, () => {
    for (let k = 0; k < 100000; k++) line_of(BigInt(random(Number(size(r)))), r);
  });
  time(name, "read a 60-line window", 1000, () => {
    for (let k = 0; k < 1000; k++) {
      const j = random(Math.max(1, lines - 60));
      read(segments(line_start(BigInt(j), r), line_start(BigInt(j + 60), r), r));
    }
  });
  const cursors = Math.min(10000, lines);
  time(name, `insert at ${cursors} cursors`, 1, () => {
    const step = Math.floor(lines / cursors);
    for (let k = cursors - 1; k >= 0; k--) {
      r = replace(line_start(BigInt(k * step), r), 0n, of_string("y"), r).fst;
    }
  });
  console.log(
    `${name}: ${text.length} units, ${text.split("\n").length} lines, ${parts.length} chunks, ` +
      `height ${height(r)}, ${retained.toFixed(1)} MB retained by the rope`,
  );
}
console.log("| Input | Operation | Count | Total ms | µs per operation |");
console.log("| --- | --- | ---: | ---: | ---: |");
for (const { input, operation, count, ms, perOp } of rows) {
  console.log(`| ${input} | ${operation} | ${count} | ${ms.toFixed(1)} | ${perOp.toFixed(2)} |`);
}
