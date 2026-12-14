# Compile Agda programs to WASI 0.2 components

The owner wants the Wasm backend ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md))
to use WASI: the preview 2 component model with the WASI 0.2 interfaces,
with 0.3 async in view. This record fixes the output format, the foreign
library, where the UI framework uses WASI, and how it is tested. The work
follows the browser Wasm UI steps.

## Output: components with WIT worlds

`ag2o build --target wasi` emits a component: the core GC module that
`Wasm_emit` already writes, wrapped in the component layers (types, imports,
canonical lift and lower, exports) of a WIT world. Ag2O encodes the component
binary itself, like the core module, with no third-party encoder in
production; the WIT worlds it targets are written in the repository. A
program's world is chosen by its root:

- `wasi:cli/command` for a program whose `main : IO ⊤` runs once;
- `wasi:http/proxy` for a server whose `handle` answers requests.

Strings cross the canonical ABI as UTF-8 lists, which the core module reads
into its own string representation (the browser path uses JS String
Builtins; WASI has no JS host, so the core module also owns an array
representation). 0.3 async maps a task's `await` onto a component future;
until it ships, blocking calls through `wasi:io` pollables keep the same
Agda interface, so programs do not change when it lands.

## The foreign library `ag2o-ffi_wasi`

A foreign library ([decision 1328](1328_agda_libraries.md#foreign-libraries-amended)),
generated from the WIT packages as `ffi_js.dom` is from WebIDL, with one
module per interface:

| Module | Interfaces |
| --- | --- |
| `ffi_wasi.cli` | `wasi:cli` environment (args, env), stdin/stdout/stderr, exit |
| `ffi_wasi.filesystem` | `wasi:filesystem` types and preopens |
| `ffi_wasi.clocks` | `wasi:clocks` monotonic and wall clocks |
| `ffi_wasi.random` | `wasi:random` |
| `ffi_wasi.http` | `wasi:http` incoming-handler, outgoing-handler and types |

Its postulates are bound with `{-# COMPILE WASM name = import #-}`, which
names a WIT import instead of JavaScript code; the same trust rules apply:
only postulates, never with `--safe`, every binding listed in the output.
Effects enter a program only through this library at its root, as
`AGENTS.md` requires of the checker itself: a library takes values and
returns descriptions, and the program's `main` or `handle` performs them.
The owner's file, stdio, network and process examples run on it.

## WASI in the UI framework

Server components, server-side rendering and `expose`d server functions run
as one `wasi:http/proxy` component: the server partition of a page
([decision 1342](1342_javascript_foreign_interface.md)) compiles to it, and
the client partition compiles to Wasm GC for the browser. One Agda codebase
therefore serves both sides; the server's `fetch` and backend reads are
`wasi:http` outgoing requests and the component's own state, and streaming
SSR writes the response body stream boundary by boundary.

## Testing

No WASI runtime is on the developers' `PATH` here. The Nix store has
wasmtime 40.0.2 as a library (`wasmtime-40.0.2-lib`), so the flake pins a
`wasmtime` CLI package from the same nixpkgs and `./x` puts it on the test
path; CI gets it from the flake, as it gets OxCaml and Agda. Tests run each
component under wasmtime (`wasmtime run` for commands, `wasmtime serve` for
`wasi:http`) and compare stdout, files and HTTP responses with the
evaluator's results, as the JavaScript and Wasm conformance runs do. Without
wasmtime a test reports that it skipped, never that it passed.

## Increments

1. Strings in the core module (shared with the browser step).
2. A `wasi:cli` hello world and a program that reads a file.
3. `wasi:http` server-side rendering of the Search page.
4. Server functions and streaming SSR at Suspense boundaries.
