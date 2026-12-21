# Wait for the second record pattern's domain

Release A (097b32a33) and B (the [change](../../../decisions/3327_second_record_pattern.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5125 and 1.5200 seconds
of user CPU. Maximum resident sizes were 203325440 and 202948608
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7150
and 2.7150 seconds with peak resident sizes of 274284544 and 273711104 bytes.

Mean CPU rose by 0.5% on Substitution and was unchanged on
Function-universe. Instruction counts and peak resident sizes fell
slightly on both. These runs preceded integration of 73142ed6f.

Agda 2.8.0 with double checking and B accept the example below.
A fails at the pattern binder. Both Agda and B reject replacing
the final argument with `true` or an underscore.

```agda
{-# OPTIONS --without-K #-}
module Test where
open import Agda.Builtin.Bool using (Bool; true)
record R : Set where
  no-eta-equality
  pattern
  constructor mk
  field b : Bool
postulate
  use : {A : Set} → (Bool → A → Bool) → A → Bool
  r : R
test : Bool
test = use (λ a (mk x) → x) r
```
