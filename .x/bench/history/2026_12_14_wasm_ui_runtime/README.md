# The UI runtime written in Agda: Wasm against JavaScript

[Decision 1367](../../../decisions/1367_agda_ui_runtime.md) compiles one
Agda program, `apps/agda_demo/wasm_demos.agda` (the markup counter and a
keyed todo list on `ffi_ui.run`), with `--target wasm` and with
`--target js`. The page mounts both builds, and the browser tests require
the same DOM after every event. These are the sizes and update latencies of
the two builds of the same program.

Setup: Apple Silicon, shared and loaded host, Node 26.13.1, Playwright's
Chromium 159.0.8154.6, the page built by Vite and served statically.

## Size

| Artifact | Bytes | gzip -9 | Brotli |
| --- | ---: | ---: | ---: |
| `wasm_demos.wasm` with the name section | 128,723 | 26,485 | 18,753 |
| `wasm_demos.wasm` without it (the default) | 78,609 | 19,107 | 12,811 |
| `wasm_demos.mjs`, the Wasm host module | 3,178 | 1,066 | |
| `wasm_demos_js.mjs`, the JavaScript build | 81,749 | 16,096 | 11,094 |

Of the 78.6 KB module, code is 70.3 KB, the function section 3.5 KB, the
element section 3.1 KB and imports 1.2 KB. The name section held 50.1 KB of
Agda names, so `Wasm_emit.emit` now writes it only with `~names:true`,
which the conformance tests use, and the committed module is the 78.6 KB
one.

## Update latency

Each figure is the median of five rounds of `button.click()` in a loop
inside the page, which runs the handler, the action and every DOM update
synchronously. The todo list grows by one item per `Add`, so later rounds
run on longer lists (3 items at the start, 253 at the end).

| Event | Wasm | JavaScript |
| --- | ---: | ---: |
| Counter `Increment` (2,000 per round) | 9.2 µs | 6.3 µs |
| Todo `Add` (50 per round) | 206 ms | 255 ms |
| Todo `Reverse` (50 per round) | 307 ms | 384 ms |

The rounds of `Add` took 12, 72, 206, 365 and 658 ms per event in Wasm
(12, 114, 255, 567 and 1,030 ms in JavaScript): the cost grows faster than
the list. Both builds run the same reconciliation, which looks each key up
in the old rows (quadratic in the list) and compares keys with the
prelude's `_≟ˢ_`, which converts both strings to lists of characters on
each comparison. On the counter, the Wasm build pays for an imported call
per DOM operation and for boxed naturals and closures; on the list, it is
about 20% faster because the work is in Agda code rather than DOM calls.

## Next

- A map from keys to rows in `ffi_ui.run` (or keys compared without
  character lists) removes the quadratic factor; measure again then.
- Small naturals without allocation, in both backends.
- Batch reruns per action, as `ui_runtime.ts` does.
