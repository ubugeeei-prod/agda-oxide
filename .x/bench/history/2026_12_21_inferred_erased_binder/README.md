# Preserve erasure when inferring a lambda domain

Release A (072f42858) and B (the [change](../../../decisions/3332_inferred_erased_binder.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3675 and 1.3850 seconds
of user CPU. Maximum resident sizes were 203505664 and 202850304
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1475
and 2.3200 seconds with peak resident sizes of 274448384 and 273924096 bytes.

Both initial CPU means increased under concurrent load. On the
[Substitution repeat](substitution_repeat.tsv), CPU rose from 0.9000
to 0.9075 seconds and peak RSS from 202539008 to 202604544 bytes.
The [Function-universe repeat](function_universe_repeat.tsv) took
1.7500 and 1.7425 seconds with peak resident sizes of 273268736
and 273301504 bytes. All outputs matched again.

Agda 2.8.0 with double checking and B check the following case.
A reports WrongQuantityInLambda. Replacing `f {x}` with `x`
gives VariableIsErased in both Agda and B.

```agda
{-# OPTIONS --without-K --erasure #-}
module Test where
open import Agda.Builtin.Bool using (Bool; true)
postulate
  use : {A : Set} → A → A → Bool
  f : {@0 x : Bool} → Bool
test : Bool
test = use (λ (@0 x) → f {x}) (λ (@0 y) → f {y})
```
