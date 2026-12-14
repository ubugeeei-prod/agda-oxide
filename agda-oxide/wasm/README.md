# WebAssembly backend

[`Wasm_emit`](wasm_emit.mli) emits a WebAssembly GC module from the lifted
[erased IR](../erase/README.md). Every value is an `anyref`:

| Agda | Wasm |
| --- | --- |
| `Nat` (builtin) | a struct holding an `i64`; leaving the `i64` range traps |
| `Bool` (builtin) | an `i31ref` |
| constructor or record | a struct of its datatype, tag and an array of fields |
| closure | a struct of its table slot and an array of captured values |
| erased value | `null` |

Each definition is a function over `anyref` parameters; a constant is
computed once and cached in a global; a self tail call is a `loop`. Applying
a closure goes through one `apply` function and `call_indirect` into a table
of trampolines that unpack the captured values. The module exports its
constants and readers (`__kind`, `__nat`, `__bool`, `__datatype`, `__tag`,
`__size`, `__field`) for a host to read values back.

Strings, characters, floats, words, foreign bindings and coinductive records
are refused with the construct named. The binary encoding is owned here, with
no third-party encoder.

Every module of the JavaScript backend's [conformance runs](../js/README.md)
also runs as Wasm under Node and must give the evaluator's values: 151 values
in 110 modules agree, and 12 modules are refused for strings or characters.
[Decision 1341](../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md) ·
[LEB128 model](wasm_emit.agda) · [Tests](wasm_emit_test.ml)
