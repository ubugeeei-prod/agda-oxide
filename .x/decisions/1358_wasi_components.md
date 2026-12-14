# Compile Agda programs to WASI 0.3 components

The owner wants the Wasm backend ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md))
to use WASI at its newest release, with the component model's native async.
This record fixes the target versions, the output format, the foreign
library, how the UI framework's async maps onto the component model, and how
it is tested. The work follows the browser Wasm UI steps.

## What is current (checked 2026-12-14)

From the primary sources:

- **WASI** (WebAssembly/WASI releases): v0.3.0 on 2026-06-11, v0.3.1 on
  2026-08-11, v0.3.2 on 2026-10-13 and **v0.3.3 on 2026-12-08**. The 0.2 line
  ended at v0.2.12 (2026-06-02). The README calls WASI 0.3 (Preview 3) the
  current preview, built on 0.2, replacing its explicit streams and polling
  with the component model's `future` and `stream`.
- **Component model** (WebAssembly/component-model): 0.3.0 was the first
  release with native concurrency (async functions, `stream<T>`,
  `future<T>`, new canonical built-ins, the 🔀 gate); 0.3.1 added `map<K, V>`
  (🗺️) and the `implements`/`external-id` attributes (🏷️); 0.3.3 added
  cooperative threads (🧵).
- **wasmtime** (bytecodealliance/wasmtime releases): the newest stable
  release is **v51.0.1** (2026-12-04; v51.0.0 on 2026-11-20), and
  v52.0.0-rc.1 appeared on 2026-12-05. The v51 notes fix component-model-async
  behaviour and WASIp3 `wasi:http` request bodies and make outgoing WASIp3
  request buffering configurable. Its stability-tiers page lists
  `component-model-async`, `gc`, `function-references` and
  `exception-handling` as Tier 1 proposals, and `stack-switching` as work in
  progress in Cranelift on x86_64 only. I could not confirm from those pages
  which of these are on by default in the CLI; the pinning step records the
  exact flags.

The only wasmtime here is a Nix store library, `wasmtime-40.0.2-lib`, which
predates these releases.

## Targets

- **Primary:** components for WASI 0.3.3 with component-model async, run by
  wasmtime 51.0.1. The flake pins the release archive by hash, and CI uses
  the flake, as it does for OxCaml and Agda; the pin moves to v52 when it is
  stable.
- **Fallback to 0.2.12** only for a host without WASI 0.3: a runtime older
  than the 0.3 releases, such as the wasmtime 40 in the local Nix store. The
  same Agda program targets both; the 0.2 build emulates `stream` and
  `future` with `wasi:io` pollables behind the same Agda interface.
- **Browser:** Wasm GC core modules, with `wasm:js-string` builtins for
  strings where the browser supports them and an owned array representation
  otherwise ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md)).
  Components reach a browser only through a transpiler, so the client side
  stays a core module with a thin JS host.

## Output: components with WIT worlds

`ag2o build --target wasi` emits a component: the core GC module that
`Wasm_emit` already writes, wrapped in the component layers (types, imports,
canonical lift and lower, exports) of a WIT world, encoded by Ag2O itself
with no third-party encoder in production. A program's world follows from
its root: `wasi:cli/command` for a `main : IO ⊤`, and the `wasi:http` 0.3
service world for a server whose handler is exported async-lifted.

## Async maps onto the component model directly

| Agda (`ui.core`) | Component model 0.3 |
| --- | --- |
| `Task A` (`fetch`, `delay`, `call-remote`) | an async import call returning `future<A>`; the scheduler suspends the task's `Prog` at the call |
| `async` signal, one generation per input | a `future` per generation; a superseded generation's future is dropped (cancelled) |
| server function (`expose`), RPC | an async-lifted export taking and returning serialisable values |
| streaming SSR at `Suspense` boundaries | the response body as `stream<u8>`, written shell first, then each boundary as its future resolves |
| a page's server partition | one `wasi:http` 0.3 handler component |

So one Agda codebase serves the server side as a WASI component and the
client side as Wasm GC in the browser. Cooperative threads (🧵), GC in
components, stack switching and shared-everything threads are adopted as
each ships behind a stable flag in the pinned runtimes; until then the
scheduler is single-threaded and suspends at async calls only.

## The foreign library `ag2o-ffi_wasi`

A foreign library ([decision 1328](1328_agda_libraries.md#foreign-libraries-amended)),
generated from the WIT packages as `ffi_js.dom` is from WebIDL:
`ffi_wasi.cli` (args, env, stdio, exit), `ffi_wasi.filesystem`,
`ffi_wasi.clocks`, `ffi_wasi.random` and `ffi_wasi.http` (handler and
outgoing requests). Postulates are bound with
`{-# COMPILE WASM name = import #-}`, naming a WIT import; the trust rules
are unchanged: only postulates, never with `--safe`, and every binding is
listed in the output. Effects enter only through this library at the
program's root, as `AGENTS.md` requires. The owner's file, stdio, network
and process examples run on it.

## Testing

Tests run each component under the pinned wasmtime (`run` for commands,
`serve` for `wasi:http`) and compare stdout, files and HTTP responses with
the evaluator's results, as the JavaScript and Wasm conformance runs do.
Without the runtime a test reports that it skipped, never that it passed.

## Increments

1. Strings in the core module (shared with the browser step).
2. A `wasi:cli` hello world and a program that reads a file.
3. `wasi:http` server-side rendering of the Search page, async-lifted.
4. Server functions and streaming SSR at Suspense boundaries.
