# Strings, characters, floats and words in the Wasm GC backend

The Wasm GC emitter ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md))
refused every module that used text, floats or words: 11 of the 122
conformance modules. The owner wants the UI framework to run on Wasm, with
JavaScript only as DOM glue, and WASI at its newest version
([decision 1358](1358_wasi_components.md)). The browser and WASI need
different strings, so the emitter now offers two representations behind
one runtime.

## Two string representations, one runtime

`Wasm_emit.emit ?strings` chooses:

| Mode | A string is | Literals | Used by |
| --- | --- | --- | --- |
| `Js_strings` (default) | a JavaScript string, held as `anyref` through `any.convert_extern` | imported global constants from the module `'` | browsers, Node |
| `Owned_strings` | an `(array (mut i16))` of UTF-16 code units, never mutated once built | passive data segments copied by `array.new_data` in the start function | WASI and any host without JavaScript |

Both are UTF-16, so everything above five core operations is written once:
length, code unit, concatenation, slice, and conversion from a fresh array
of code units. In `Js_strings` mode these are the builtins `length`,
`charCodeAt`, `concat`, `substring`, `equals` and `fromCharCodeArray` from
`wasm:js-string`. In `Owned_strings` mode they are array operations. Uncons,
`primStringToList`, `primStringFromList`, `show` for naturals, integers,
characters and strings, and string literal patterns are helpers over them.
Agda characters are never surrogates (`primNatToChar` maps them to U+FFFD),
so UTF-16 is a faithful encoding, and the component model can lift and
lower it directly with `string-encoding=utf16`.

The array type is `(array (mut i16))` in a recursion group of its own,
because `fromCharCodeArray` names exactly that canonical type. The other
data types share one recursion group, which keeps the struct of a natural
and the struct of a word (both one `i64`) distinct for `ref.test`.

## Other values

| Agda | Wasm |
| --- | --- |
| `Char` | `i31ref` of the code point with bit 30 set, so a host tells it from a Boolean |
| `Float` | a struct of one `f64` |
| `Word64` | a struct of one `i64`, distinct from a natural's |

Character predicates and simple case mappings use the checker's Unicode
15.1 tables, as the JavaScript backend does. They are `(array i32)` globals
filled from passive data segments by the start function, emitted only into
a module that uses them, and searched by binary search. `show` follows the
JavaScript runtime's Haskell escapes, including `\&` after `\SO` before `H`
and after a numeric escape before a digit. A word of 2⁶³ or more converted
to a natural traps, as a natural beyond `i64` does.

## Support and flags (checked 2026-12-14)

From MDN's browser compatibility data:

| Feature | Chrome | Firefox | Safari | Node |
| --- | --- | --- | --- | --- |
| Wasm GC | 119 | 120 | 18.2 | 22 |
| `wasm:js-string` builtins and imported string constants | 130 | 134 | 26.2 | 24 (V8 13.6) |

Neither needs a flag in those versions. The host compiles with
`{ builtins: ["js-string"], importedStringConstants: "'" }`. An engine with
Wasm GC but without the builtins (Safari 18.2 to 26.1) ignores the option;
the host then supplies the same six functions and one global per literal as
ordinary imports, which the builtins proposal defines as the polyfill. That
fallback keeps one browser binary. WASI hosts have no JavaScript, so a WASI
build uses `Owned_strings`.

Locally, Node 26.13.1 runs both modes without flags.

## Evidence

- The 122 conformance modules ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md#evidence))
  now all compile to Wasm in both modes: 175 values in 122 modules agree
  with the evaluator, none are refused and none trap. The test fails if the
  owned-string module and the JavaScript-string module disagree on any
  value or trap.
- `wasm_emit_test` covers text literals with non-ASCII and astral code
  points, append, equality, list conversions, uncons, `show` with escapes,
  character classes and case mappings, `primNatToChar` wrapping and
  surrogates, string and character literal patterns, floats and words, in
  both modes.
- The UTF-16 section of the [emitter model](../../agda-oxide/wasm/wasm_emit.agda)
  checks surrogate encoding and decoding at the boundaries. These are
  checked examples, not a proof over every code point.

## Open questions

- Naturals stay a struct of an `i64` that traps beyond 2⁶³ − 1. Small
  naturals as `i31ref` with a limb-array bignum fallback need a free tag in
  `i31ref` (characters and Booleans use it now) and Wasm bignum division and
  decimal conversion. That is the next step for naturals, measured against
  the current representation.
- `Js_strings` uses `substring` for uncons; V8 shares the slice, other
  engines may copy.
