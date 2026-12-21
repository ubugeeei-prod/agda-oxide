# Invert a variable applied to the fresh binder

Release A (c9e983d18) and B (the [change](../../../decisions/3312_eta_variable_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9300 and 0.9775 seconds
of user CPU. Maximum resident sizes were 203243520 and 202948608
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2325
and 2.0975 seconds with peak resident sizes of 275202048 and 274186240 bytes.

The first Substitution series increased mean user CPU by 5.1%.
The [Substitution repeat](substitution_repeat.tsv) rose from 1.4725
to 1.5025 seconds and peak RSS decreased from 203833344 to 203161600
bytes. The [Function-universe repeat](function_universe_repeat.tsv)
rose from 2.3675 to 2.4875 seconds and peak RSS from 275005440 to
275234816 bytes. Mean retired instruction counts changed by less
than 0.2% across both pairs of series. The native suite was active
during the repeats. Every output matched within its workload.

After the native suite finished, another [Substitution](substitution_after.tsv)
series averaged 1.1125 and 0.9575 seconds with peak RSS of 202801152
and 204193792 bytes. [Function-universe](function_universe_after.tsv)
averaged 1.9025 and 1.8575 seconds with peaks of 274186240 and
272629760 bytes. All outputs matched. Timing varied in both directions.

## Inverse

```agda
{-# OPTIONS --without-K #-}
module Test where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
postulate
  A : Set
  D : (A → A) → Set
record R : Set where
  field
    x : A
    h : {P : A → A} → D P
postulate
  E : Set → Set → Set
  iso : ∀ {X Y} (f : X → Y) (g : Y → X) →
        (∀ y → f (g y) ≡ y) → (∀ x → g (f x) ≡ x) → E X Y
law : E R (Σ A (λ _ → {P : A → A} → D P))
law = iso (λ r → R.x r , (λ {P} → R.h r {λ x → P x})) (λ y → record { x = _ ; h = _ }) (λ _ → refl) (λ _ → refl)
```
