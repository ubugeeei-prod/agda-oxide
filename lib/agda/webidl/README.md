# WebIDL

`ag2o-webidl` generates Agda bindings from WebIDL. `webidl.generate` is a
safe Agda program: it reads interfaces with an optional parent, attributes and
operations, and writes a module of opaque types and postulates whose
`{-# COMPILE JS #-}` glue converts each value between the JavaScript backend's
representation and the host's. The examples at the end of the module check
the lexer, the parser and the emitted glue by evaluation.

| WebIDL | Agda | Glue |
| --- | --- | --- |
| `interface I : P` | `I : Set`, `I-as-P : I → P` | identity |
| `attribute T a` | `I-a : I → JS T`, `set-I-a : I → T → JS ⊤` | property |
| `readonly attribute T a` | `I-a : I → JS T` | property |
| `R op(A x, …)` | `I-op : I → A → … → JS R` | method call |
| `DOMString`, `boolean`, `double` | `String`, `Bool`, `Float` | none |
| `unsigned long` | `Nat` | read as the number itself; passed through `Number` |
| `undefined` | `⊤` | discarded |
| `T?` | `Maybe T` | `null` ↔ `nothing` |
| `EventListener` | `Event → JS ⊤` | the action runs per event |

Each postulate also gets a `{-# COMPILE WASM #-}` binding for the Wasm GC
backend: an `action` over the kinds of its arguments and result (`nat`,
`bool`, `float`, `maybe`, `callback`, `unit` or `any`) and the JavaScript
function the host module imports for it
([decision 1366](../../../.x/decisions/1366_wasm_foreign_imports.md)).

An interface named `Window` also gives `window : JS Window`. Variadic,
overloaded and union members, dictionaries, enums and promises are outside
the subset; the generator reports that instead of guessing.

The JavaScript backend compiles the generator, and Node runs it on
[`ffi_js/dom.webidl`](../ffi_js/ffi_js/dom.webidl) to produce
[`ffi_js.dom`](../ffi_js/ffi_js/dom.agda). The backend's tests regenerate the
module and require the committed copy to match.

```sh
ag2o build --target js --export generate -o generate.mjs \
  lib/agda/webidl/webidl/generate.agda
node -e 'import("./generate.mjs").then(m => process.stdout.write(
  m.generate("ffi_js.dom", require("fs").readFileSync(
    "lib/agda/ffi_js/ffi_js/dom.webidl", "utf8"))))' \
  > lib/agda/ffi_js/ffi_js/dom.agda
```
