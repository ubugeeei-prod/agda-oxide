# Wait for the function applied to an erased implicit argument

Release A (59ecec556) and B (the [change](../../../decisions/3336_erased_implicit_operand.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1975 and 1.2375 seconds
of user CPU. Maximum resident sizes were 203702272 and 203882496
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0300
and 2.1450 seconds with peak resident sizes of 273907712 and 275398656 bytes.

Initial user CPU and peak RSS increased on both workloads.
The [Substitution repeat](substitution_repeat.tsv) averaged 1.3100
and 1.1525 seconds with peaks of 202899456 and 204079104 bytes.
The [Function-universe repeat](function_universe_repeat.tsv)
averaged 2.5075 and 2.4825 seconds with peaks of 277053440 and
274628608 bytes. All outputs matched again. Instructions changed
by less than 0.2% even as CPU time varied under concurrent work.

Agda 2.8.0 with double checking and B accept the example below.
A rejects the use of x. Removing the quantity from g still
gives VariableIsErased in both Agda and B.

```agda
{-# OPTIONS --without-K --erasure #-}
module Test where
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
postulate
  cong : {A B : Set} {x y : A} → (h : A → B) → x ≡ y → h x ≡ h y
  g : @0 Bool → Bool
test : _≡_ {A = {@0 x : Bool} → Bool} (λ {x = x} → g x) (λ {x = x} → g x)
test = cong {B = {@0 x : Bool} → Bool} (λ f {x = x} → f x) (refl {x = g})
```
