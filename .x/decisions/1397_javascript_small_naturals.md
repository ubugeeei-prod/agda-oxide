# Small naturals in the JavaScript backend

The JavaScript backend ([decision 1341](1341_compile_agda_to_javascript_and_wasm.md))
held every builtin natural as a `bigint`. The Agda editor
([decision 1362](1362_agda_code_editor.md)) is to replace Monaco. Its
offsets, line counts and break positions are naturals, and as `bigint`s
they cost heap and time: a 1M-line file kept 77 MB of break offsets. The
Wasm backend moved to small naturals with a bignum fallback in
[decision 1365](1365_wasm_strings.md#naturals-amended). This record fixes
the contract for JavaScript.

## The contract

- **Normal form.** A natural up to `Number.MAX_SAFE_INTEGER` (2⁵³ − 1) is a
  `number`, and a larger one is a `bigint`. Every natural the compiled code
  produces is in this form, so equal naturals have one representation.
- **Comparison.** `===` decides equality, because a `number` and a
  `bigint` in normal form are never equal. `<` compares a `number` with a
  `bigint` exactly. Neither needs a helper.
- **Arithmetic.**
  - `$natAdd`, `$natSub`, `$natMul`, `$suc`, `$pred`, `$divHelper` and
    `$modHelper` take a fast path when their operands are `number`s.
  - The fast path keeps a result only when it is at most the limit. A sum
    or product of two safe integers whose true value is at most 2⁵³ − 1 is
    exact. A true value of 2⁵³ or more rounds to at least 2⁵³, so the test
    never keeps an inexact result.
  - Division uses `(t - t % d) / d`, whose operations are all exact.
  - Every other case computes in `bigint` and normalises with `$nat`.
- **Literals and splits.**
  - A literal up to 2⁵³ − 1 is emitted as a number literal, and a larger one
    as a `bigint` literal.
  - A split tests `x === 0` and binds `$pred(x)`.
  - `primCharToNat` is the code point itself.
  - `primWord64ToNat` normalises. Words stay `bigint`.
- **Types.** The `.d.ts` declares `export type Nat = number | bigint` and
  uses it for every builtin natural. A datatype that is itself called `Nat`
  gets another name.
- **Host helpers.** Every module exports three functions for hosts, and
  their names are reserved:
  - `natToNumber(n)` returns the number, or throws a `RangeError` for a
    `bigint`.
  - `natFromNumber(x)` accepts a non-negative safe integer and throws a
    `RangeError` otherwise.
  - `natCompare(a, b)` answers -1, 0 or 1.
- **Conformance.** The expected values are the evaluator's normal forms,
  printed with the same literal rule. The driver tells `number` from
  `bigint`, so every agreement also checks normalisation. The Wasm readers'
  results go through the same rule before they are compared.

## Foreign code and hosts

A `COMPILE JS` binding that returns a natural must return it in normal
form. The WebIDL generator no longer wraps an `unsigned long` result in
`BigInt`: every `unsigned long` is below 2³², so the number itself is the
normal form. Arguments still pass through `Number`, which also reads a
natural held as a `bigint`, so WebIDL never sees one. `ffi_js.dom` is
regenerated. The `COMPILE WASM` glue is unchanged, because a Wasm `nat`
crosses as an `i64`, which JavaScript sees as a `bigint`
([decision 1366](1366_wasm_foreign_imports.md)).

The hosts follow the contract:

- The editor converts offsets with `natFromNumber` and `natToNumber`.
- The UI runtime of `apps/agda_demo` writes a numeric attribute from a
  `number` as well as a `bigint`. It cannot tell a natural from a `Float`
  any more, so a `Float` attribute now shows its number instead of nothing.
- `core_bench.mjs` passes numbers.
- The committed outputs under `apps/*/generated` are regenerated.

## Evidence

- `js_emit_test` adds a module around the boundary that agrees with the
  evaluator. It runs in the JavaScript build, the lifted build and both
  Wasm builds. Its cases cover:
  - 2⁵³ − 1, 2⁵³ and 2⁵³ + 1, reached by sums, differences, products,
    successors and predecessors;
  - `div-helper` and `mod-helper` on both sides of the limit;
  - comparisons, a literal split on a natural computed from bigints, `show`
    of naturals and integers, words, floats and characters;
  - the three host helpers, including their `RangeError`s.
- All 127 conformance modules still agree, in Node 26 and Node 22.
- The [object model](../../agda-oxide/js/js_emit.agda) proves two facts
  about the normal form for every natural: it reads back as the natural,
  and it is injective, so `===` decides equality. It also proves that the
  fast path of `$natAdd` agrees with normalising the sum. The boundaries
  are checked on examples. The
  [erasure model](../../agda-oxide/erase/erase.agda)'s split proof carries
  over unchanged.

The [measurements](../bench/history/2026_12_15_javascript_small_naturals/README.md)
compare `core_bench.mjs` before and after the change.

## Open questions

- Packing the break offsets into a typed array would cut the heap further.
  That needs a representation of `List ℕ` that the backend does not have.
- A range analysis could drop the type tests where naturals are provably
  small.
