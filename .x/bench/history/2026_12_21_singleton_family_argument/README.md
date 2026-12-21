# Compare stuck families at a singleton argument

Release A (b65ec5b43) and B (the [change](../../../decisions/3342_singleton_family_argument.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3350 and 1.3450 seconds
of user CPU. Maximum resident sizes were 204275712 and 205225984
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0950
and 2.2500 seconds with peak resident sizes of 276201472 and 273989632 bytes.

Initial CPU increased on both controls. The [Substitution repeat](substitution_repeat.tsv)
averaged 1.5200 and 1.5625 seconds with peak resident sizes of 204521472
and 205406208 bytes. The [Function-universe repeat](function_universe_repeat.tsv)
averaged 2.7650 and 2.8400 seconds with peaks of 276267008 and 275120128
bytes. Both repeats preserved the outputs. CPU rose by about 2.8% on
both repeats under load. Mean instructions changed by less than 0.2%.
These measurements predate integration of c15d3820a.

Agda 2.8.0 with double checking and B check seven definitions. A leaves
an implicit argument unresolved. Agda and B reject both disabling eta
on Lift and changing its parameter and point to Nat and zero.

```agda
{-# OPTIONS --without-K #-}
module Test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_)
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
U = Lift ⊤
E : Nat → (U → Set) → Set
E zero P = ⊤
E (suc n) P = P (lift tt)
postulate
  make : {A : Set} {x y : A} → (n : Nat) → E n (λ _ → x ≡ y)
test : {A : Set} (n : Nat) (g h : U → A) → E n (λ i → g i ≡ h i)
test n g h = make n
```

Running the workloads separately after the build reduced the CPU
difference to under 0.6% on each. [Substitution](substitution_final.tsv)
took 0.9000 and 0.9050 seconds with peaks of 203997184 and 204144640
bytes. [Function-universe](function_universe_final.tsv) took 1.7750
and 1.7825 seconds with peaks of 274219008 and 273170432 bytes.
All outputs still matched.
