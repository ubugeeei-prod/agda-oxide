# Inspecting the carrier of a composition

[Decision 2289](../../../decisions/2289_composition_carrier.md) changes
one observation in Eval.project. The [raw runs](runs.tsv) compare
pinned release builds on 650a4a39e in ABBA BAAB order. Both include
an experimental retry of pending instances before a postponed local
split. Only nat7 forces the carrier of a projected composition. Each
sample used a fresh process on the shared M5 Pro under `/usr/bin/time -lp`
with `check --diagnostics compact --jobs 1 --include . --include CUBICAL`.
The limits and evaluator were the defaults.

| Input | Definitions | Mean wall | Mean user CPU | Mean peak RSS | Mean instructions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Boxes | 129 | unchanged | unchanged | +0.30% | +0.22% |
| Prefix | 4 | −10.05% | −5.63% | −0.02% | −0.18% |

Every run succeeded with identical output for each input. The shared
machine and short durations limit timing comparisons. Prefix is the
[Group.Base prefix](../2026_12_16_successor_fields/README.md).
For Boxes, use the following module with the test repeated as test0
through test127. Agda 2.8.0 checked the same 128 definitions and P.

```agda
{-# OPTIONS --safe --cubical --lossy-unification #-}
module Boxes where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
P : Set → Set₁
P X = Σ Set (λ _ → Set)
test : (A : Set) (p : P A) (φ : I) →
   fst (primHComp {A = P A} {φ} (λ _ _ → p) p) ≡
   primHComp {A = Set} {φ} (λ _ _ → fst p) (fst p)
test A p φ i = primHComp {A = Set} {φ} (λ _ _ → fst p) (fst p)
```
