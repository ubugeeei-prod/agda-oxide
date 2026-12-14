// Measure the rope's load in a Wasm GC build, as core_bench.mjs measures it
// in the JavaScript build.
//
//   ag2o build --target wasm --include lib/agda/prelude --include lib/agda/editor \
//     --include .x/bench/editor --export nil --export chunk --export load \
//     --export units --export lines -o _build/wasm_load.wasm .x/bench/editor/wasm_load.agda
//   node --expose-gc .x/bench/editor/wasm_load.mjs _build/wasm_load.wasm synthetic:10000000:long
//
// Inputs are named as for core_bench.mjs. Every load is checked against the
// source's length and line count, so a wrong rope fails the run.
import { readFileSync } from "node:fs";
import { resolve } from "node:path";

const [wasmPath, ...inputs] = process.argv.slice(2);
const glue = await import(resolve(wasmPath.replace(/\.wasm$/, ".mjs")));
const x = await glue.instantiate(readFileSync(wasmPath));
const nat = (v) => {
  switch (x.__kind(v)) {
    case 0:
      return Number(x.__nat(v));
    default:
      throw new Error("not a natural below 2^63");
  }
};

// The host's chunking contract, as in core_bench.mjs.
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
const synthetic = (units, kind) => {
  const line =
    kind === "short" ? "x\n" : "  foo : ∀ {A : Set} → List A → ℕ -- a line of Agda-like text\n";
  return line.repeat(Math.ceil(units / line.length)).slice(0, units);
};

for (const input of inputs) {
  const [kind, units, shape] = input.split(":");
  const text = kind === "synthetic" ? synthetic(Number(units), shape) : readFileSync(input, "utf8");
  const name = kind === "synthetic" ? input : input.split("/").pop();
  const parts = chunks(text);
  let list = x.nil();
  for (let i = parts.length - 1; i >= 0; i--) list = x.chunk(parts[i], list);
  globalThis.gc?.();
  const before = process.memoryUsage().heapUsed;
  const start = performance.now();
  const r = x.load(list);
  const ms = performance.now() - start;
  list = null;
  globalThis.gc?.();
  const retained = (process.memoryUsage().heapUsed - before) / 1e6;
  if (nat(x.units(r)) !== text.length) throw new Error(`${name}: the rope's size differs`);
  if (nat(x.lines(r)) !== text.split("\n").length - 1) throw new Error(`${name}: the rope's breaks differ`);
  console.log(`${name}: load ${ms.toFixed(1)} ms, ${retained.toFixed(1)} MB retained`);
}
