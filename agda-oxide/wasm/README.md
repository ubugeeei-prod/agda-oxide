# WebAssembly backend

[`Wasm_emit`](wasm_emit.mli) emits a WebAssembly GC module from the lifted
[erased IR](../erase/README.md). Every value is an `anyref`:

| Agda | Wasm |
| --- | --- |
| `Nat` (builtin) | an `i31ref` of n + 2 below 2³⁰ − 2, a struct of an `i64` below 2⁶³, else a struct of base-2³² limbs |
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
constants and readers (`__kind`, `__nat`, `__nat_limbs`, `__nat_limb`,
`__bool`, `__char`, `__float`, `__word`, `__datatype`, `__tag`, `__size`,
`__field`, and `__string_length`/`__string_unit`/`__nat_digits` when it uses
strings) for a host to read values back. Each natural has one
representation, the smallest that holds it; small naturals take inline fast
paths and larger ones the runtime's limb arithmetic
([decision 1365](../../.x/decisions/1365_wasm_strings.md#naturals-amended)).

With `Js_strings` a host instantiates with
`{ builtins: ["js-string"], importedStringConstants: "'" }`.
[Decision 1365](../../.x/decisions/1365_wasm_strings.md) records engine
support and the polyfill for engines without the builtins.

Foreign bindings and coinductive records are refused with the construct
named. The binary encoding is owned here, with no third-party encoder.

The JavaScript backend's [conformance runs](../js/README.md) compare
accepted modules with the evaluator under Node in both string modes.
[Decision 1629](../../.x/decisions/1629_wasm_emitter_modules.md) maps the
private emitter modules and records the output and allocation checks.
[Decision 1341](../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md) ·
[LEB128 and UTF-16 model](wasm_emit.agda) · [Tests](wasm_emit_test.ml)
