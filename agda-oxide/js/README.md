# JavaScript backend

`ag2o build --target js -o OUT.mjs FILE` compiles a checked module to a
self-contained ES module and writes TypeScript declarations beside it
(`OUT.d.mts`). Use `--export NAME` to choose the exported definitions.

```agda
module sum where
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)

sum : List Nat → Nat
sum [] = 0
sum (x ∷ xs) = x + sum xs

total : Nat
total = sum (1 ∷ 2 ∷ 3 ∷ [])
```

```sh
ag2o build --target js -o sum.mjs sum.agda
node -e 'import("./sum.mjs").then(m => console.log(m.total, m.sum({ tag: 0 })))'
```

prints `6 0`, and `sum.d.mts` declares
`export declare function sum(a0: List<Nat>): Nat;`.

- [`Erase`](../erase/erase.mli), shared with the other backends, lowers the checker's arena: it erases types, levels,
  `@0` and irrelevant arguments, and turns each case tree into a statement
  that tests constructors in the evaluator's order. A postulate needs a
  `{-# COMPILE JS #-}` binding; anything else it cannot compile is an error
  naming the definition.
- [`Js_emit`](js_emit.mli) prints the ES module, with its runtime inlined, and
  the declarations. Output depends only on the source.

A natural is a `number` up to `Number.MAX_SAFE_INTEGER` and a `bigint`
above, always in that normal form, so `===` and `<` compare naturals
directly; the declarations call it `Nat = number | bigint`, and every module
exports `natToNumber`, `natFromNumber` and `natCompare` for hosts
([decision 1397](../../.x/decisions/1397_javascript_small_naturals.md)).
`Bool` is `boolean`, `String` and `Char` are
`string`, other constructors are `{ tag, f0, … }` objects, and records are
objects with their field names. [Decision 1341](../../.x/decisions/1341_compile_agda_to_javascript_and_wasm.md)
records the representation, the evaluation order and the trust boundary;
[decision 1342](../../.x/decisions/1342_javascript_foreign_interface.md) the
foreign interface. The [browser demo](../../apps/agda_demo/README.md)
renders a `--safe` Agda counter.

[Erasure model](../erase/erase.agda) · [Object model](js_emit.agda) ·
[Conformance test](js_emit_test.ml) and its [per-module snapshots](../../.x/fixtures/.snap/javascript) ·
[Measurements](../../.x/bench/history/2026_12_14_javascript_backend/README.md)
