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
to a natural trapped, as a natural beyond `i64` did, until naturals gained
limbs (below).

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

## Naturals (amended)

Naturals used to be a struct of one `i64` that trapped past 2⁶³ − 1. Each
natural now has exactly one representation, the smallest that holds it:

| Natural | Wasm |
| --- | --- |
| below 2³⁰ − 2 | `i31ref` of n + 2 |
| below 2⁶³ | a struct of one `i64` |
| 2⁶³ or more | a struct of an `(array (mut i32))` of base-2³² limbs, least significant first, with no leading zero limb |

- **The free tag.** Booleans take the `i31ref` payloads 0 and 1, and
  characters set bit 30. Small naturals take the payloads from 2 to
  2³⁰ − 1, so the three ranges are disjoint.
- **Equality and zero.** Because each natural has one representation, two
  naturals in different representations are different. Zero is always the
  payload 2.
- **Fast paths.** Successor, predecessor, addition, equality and less-than
  are emitted inline with a test for two small naturals.
- **Runtime helpers.** Every other case calls a helper. When both operands
  are below 2⁶³, the helper works in `u64` with overflow checks. Otherwise
  it works on limbs:
  - addition, monus, schoolbook multiplication and comparison;
  - bit-by-bit long division for `div-helper` and `mod-helper`;
  - in-place division by a small divisor, for `show` (nine digits at a
    time) and `primNatToChar`;
  - the correctly rounded `primNatToFloat`: the top 64 bits with a sticky
    bit, scaled by a power of two;
  - the low 64 bits for `primWord64FromNat`.

  No operation traps any more. `primWord64ToNat` of a word of 2⁶³ or more
  is a bignum.
- **Literals and limbs.** A literal is emitted in its smallest
  representation. The runtime mutates limbs only while it builds them, and
  copies them before dividing in place.
- **Host readers.**
  - `__kind` answers 0 for a natural below 2⁶³ and 9 for a larger one.
  - `__nat` reads a natural of kind 0 as an `i64`.
  - `__nat_limbs` and `__nat_limb` read a natural of kind 9 without strings.
  - A module with strings also exports `__nat_digits`, its decimal string.
  - A `nat` foreign argument still crosses as an `i64`. A natural of 2⁶³ or
    more traps there, since it would read as negative.

Every helper call is bounded by the sizes of its operands, as the
JavaScript backend's `bigint` operations are. Decision 1341's
conformance modules still agree in both string modes. The Wasm test adds
cases on both sides of 2³⁰ − 2, 2⁶³ and 2⁶⁴. They cover each operation, a
split on the successor of a bignum, `show` of naturals and integers, floats,
words and characters, and they check `__nat_digits` against the limbs. The
[emitter model](../../agda-oxide/wasm/wasm_emit.agda) proves that the
payload decodes back and that the inline successor, predecessor and sum are
right for every n. It checks the representation boundaries and limb carries
and borrows on examples.

[Measured](../bench/history/2026_12_15_wasm_small_naturals/README.md) on
the editor rope's 10 MB load, the Wasm build is 6% faster and retains 26%
less heap. A first version called a helper for every operation and was 6%
slower, so the inline fast paths stay.

## Open questions

- `Js_strings` uses `substring` for uncons; V8 shares the slice, other
  engines may copy.
