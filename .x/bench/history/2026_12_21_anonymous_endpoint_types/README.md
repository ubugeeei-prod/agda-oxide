# Wait for the domains of anonymous endpoints

Release A (b65ec5b43 plus the singleton family change) and B (the [change](../../../decisions/3343_anonymous_endpoint_types.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2750 and 1.3250 seconds
of user CPU. Maximum resident sizes were 204685312 and 205012992
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6850
and 2.3925 seconds with peak resident sizes of 275333120 and 275185664 bytes.

The [Substitution repeat](substitution_repeat.tsv) averaged 1.4625
and 1.4125 seconds with peak resident sizes of 205750272 and 205144064
bytes. The [Function-universe repeat](function_universe_repeat.tsv)
averaged 2.4625 and 2.6150 seconds with peaks of 275808256 and
274579456 bytes. The outputs matched again. CPU rose on Substitution
in the first series and on Function-universe in the repeat. Instructions
changed by less than 0.3% in both series. The controls predate integration
of c15d3820a and 6e63ced62.

Agda 2.8.0 with double checking and B check five definitions.
A rejects the consumer. Replacing unit with Nat fails in Agda and B.

```agda
{-# OPTIONS --without-K #-}
module Test where
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_)
postulate
  r : (x : ⊤) → x ≡ x
  apply : {A B : Set} → A → (A → B) → B
P = (x y : ⊤) → ⊤ → x ≡ y
postulate end : Σ P (λ _ → P) → ⊤
test : ⊤
test = apply ((λ _ _ _ → r _) , (λ _ _ _ → r _)) end
```
