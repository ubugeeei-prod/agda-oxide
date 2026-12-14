# WebAssembly backend

[`Wasm_emit`](wasm_emit.mli) emits a WebAssembly GC module from the lifted
[erased IR](../erase/README.md). Every value is an `anyref`:

| Agda | Wasm |
| --- | --- |
| `Nat` (builtin) | a struct holding an `i64`; leaving the `i64` range traps |
| `Bool` (builtin) | an `i31ref` of 0 or 1 |
| `Char` | an `i31ref` of the code point with bit 30 set |
| `String` | a JavaScript string (`Js_strings`) or an owned `(array (mut i16))` of UTF-16 units (`Owned_strings`) |
| `Float`, `Word64` | a struct of one `f64` or `i64` |
| constructor or record | a struct of its datatype, tag and an array of fields |
| closure | a struct of its table slot and an array of captured values |
| erased value | `null` |

Each definition is a function over `anyref` parameters; a constant is
computed once and cached in a global; a self tail call is a `loop`. Applying
a closure goes through one `apply` function and `call_indirect` into a table
of trampolines that unpack the captured values. The runtime (strings,
`show`, Unicode tables) is emitted on first use. The module exports its
constants and readers (`__kind`, `__nat`, `__bool`, `__char`, `__float`,
`__word`, `__datatype`, `__tag`, `__size`, `__field`, and
`__string_length`/`__string_unit` when it uses strings) for a host to read
values back.

With `Js_strings` a host instantiates with
`{ builtins: ["js-string"], importedStringConstants: "'" }`.
[Decision 1365](../../.x/decisions/1365_wasm_strings.md) records engine
support and the polyfill for engines without the builtins.

Foreign bindings and coinductive records are refused with the construct
named. The binary encoding is owned here, with no third-party encoder.

Every module of the JavaScript backend's [conformance runs](../js/README.md)
also runs as Wasm under Node, in both string modes, and must give the
evaluator's values: 175 values in 122 modules agree.
[Decision 1341](../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md) ·
[LEB128 and UTF-16 model](wasm_emit.agda) · [Tests](wasm_emit_test.ml)
