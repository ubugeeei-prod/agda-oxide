# Check both arguments of a projected field before pruning

Release A (a66722eaa) and B (the [change](../../../decisions/3320_projected_family_argument.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0075 and 1.0650 seconds
of user CPU. Maximum resident sizes were 203407360 and 202768384
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9175
and 2.1675 seconds with peak resident sizes of 273694720 and 274546688 bytes.

B took more CPU on both initial runs, with a small resident size increase
on Function-universe. The repeats did not reproduce the slowdown.
[Substitution](substitution_repeat.tsv) averaged 0.9250 and 0.9200 seconds
with peaks of 202637312 and 202571776 bytes. [Function-universe](function_universe_repeat.tsv)
averaged 1.7525 and 1.7450 seconds with peaks of 271630336 bytes for both.
All outputs matched again. The controls predate integration of 93330dc0b.

The reduced case checks seven definitions. Both Agda and B reject
replacing A by M in the body.

```agda
{-# OPTIONS --without-K #-}
module Test where
record Mod : Set₁ where
  field
    F : Set → Set
    η : {A : Set} → A → F A
postulate
  _∘_ : {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
    (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) →
    ((x : A) → C (g x))
  fiber : {A B : Set} → (A → B) → B → Set
module _ (M : Mod) (A : Set) where
  opaque
    T : fiber (_∘ Mod.η M) (Mod.η M {A}) → Set
    T _ = A
```
