# Foreign bindings and the DOM in the Wasm GC backend

The owner wants the UI framework to run on Wasm with JavaScript only as DOM
glue. The Wasm emitter ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md),
[decision 1365](1365_wasm_strings.md)) refused every foreign binding, so a
program could not touch the DOM. This record adds `{-# COMPILE WASM #-}`
bindings, generates them for `ffi_js.dom` from WebIDL, and lets handlers
re-enter the module.

## Bindings

A postulate in a foreign library may carry `{-# COMPILE WASM name = binding #-}`
beside its `COMPILE JS` pragma. The trust rules of
[decision 1342](1342_javascript_foreign_interface.md) are unchanged: only
postulates, never under `--safe`, and the output lists every binding it
uses. `Erase.foreign_pragmas ~backend:"WASM"` reads them; the lowering is
shared, so a binding is a curried value that receives every argument,
types as the erased sentinel.

| Binding | Meaning |
| --- | --- |
| `identity` | an upcast of one argument |
| `pure`, `bind` | the effect `JS A` |
| `erased` | a value no code inspects, such as the type former `JS` |
| `action KINDS -> RESULT \| CODE` | an effect that calls the JavaScript function `CODE` when it runs |
| `call KINDS -> RESULT \| CODE` | a pure host function, called when the postulate is saturated |

An effect `JS A` is a closure that runs when applied to one ignored
argument, as the JavaScript backend's thunk runs when called. `pure` and
`bind` are closures over their operands, so effects compose in Wasm and only
the host functions leave it.

A kind says how a value crosses: `any` as it is (JavaScript strings under
`Js_strings`, host objects as `anyref`), `nat` as an `i64` (a `bigint`),
`bool` as an `i32`, `float` as an `f64`, `maybe` as `null` or the value,
`callback` as a closure the host runs, and `erased` not at all. The result
`unit` returns nothing. The kinds fix the import's Wasm signature, so the
engine converts at the boundary and the host code is the same as the
JavaScript backend's minus the backend's representation.

## The host module

`ag2o build --target wasm -o OUT.wasm FILE` writes the binary and `OUT.mjs`:

- `imports(exports)` builds the import object: each binding used is one
  function of the module `ffi`, numbered in first use, written as the
  pragma's code. A `callback` argument becomes a JavaScript function that
  applies the closure through the export `__apply` and runs the resulting
  effect through `__run`. This is how handlers re-enter: no `funcref` table
  is exposed, and the closure keeps its captured values.
- `instantiate(bytes)` compiles with the `wasm:js-string` builtins and
  imported string constants, or with their polyfill as ordinary imports on
  an engine without them, and returns the exports.
- The first line lists the trusted bindings.

A program's `main : JS ⊤` runs as `x.__run(x.main())`.

## WebIDL

`webidl.generate` writes a `COMPILE WASM` pragma after each `COMPILE JS`
one: `action` with the kinds of the WebIDL types (`DOMString` `any`,
`boolean` `bool`, `double` `float`, `unsigned long` `nat`, `T?` `maybe`,
`EventListener` `callback`, `undefined` `unit`) and the property access or
method call. Upcasts are `identity`. `ffi_js.dom` is regenerated, and the
backend test still requires the committed copy to equal the generator's
output. Its checked examples cover both pragmas.

## Evidence

- `js_emit_test` builds `ffi_js.hello` with `--target wasm`, checks the
  trusted-binding header, and runs `main` under Node with the same output as
  the JavaScript build.
- It also builds a program that creates a button through `ffi_js.dom`, sets
  and reads attributes (a `maybe` result), appends it to the document and
  registers a click listener. Node has no DOM, so the driver lends a
  document of plain objects, dispatches a click and reads the text the
  listener wrote through `__apply` and `__run`.
- `erase_test` checks that the WASM pragmas are read and the JavaScript ones
  ignored for the Wasm backend.

## Open questions

- Each `action` allocates a closure for its captured arguments before it
  runs. A direct call when an effect is bound immediately would avoid it;
  measure first.
- `maybe` of a `nat` or `bool` crosses as the host value, not the backend's
  representation. No generated binding uses it.
- `funcref` tables would let the host call a compiled function without a
  closure, which a reactive runtime in Wasm may want for its own entry
  points.
