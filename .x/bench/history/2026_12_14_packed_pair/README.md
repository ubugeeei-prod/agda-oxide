# Packed arguments and path boundaries

Compare ag2o779 (initial) with a18f6fcb plus
[decision 1201](../../../decisions/1201_packed_pair.md) (saturate).
Use macOS arm64, OxCaml 5.4.0+ox, and
`dune build -j 2 agda-oxide/bin/agx.exe`.

## Compatibility

With ROOT at Cubical f92da774, run
`ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/Categories/Equivalence/WeakEquivalence.agda`.
The baseline stopped on an unsolved implicit at 63:49. Inverting
the packed argument exposed a conversion at 164:7. Recovering the
copattern boundary reached a partial transport comparison at 175:26.
The candidate checked all 38 definitions at default limits. Agda 2.8.0
accepted the original with the package options. Its separate
`--ignore-interfaces --double-check` run failed in the imported
Foundations/Prelude.agda at 588:39 with `ShouldBePath`.

Agda 2.8.0 with `--no-libraries --double-check` and the reference,
cached, native and projection evaluators agreed on all 15 reduced
cases. Both field orders computed correctly. The checks rejected
a wrong reduction, a repeated or foreign field, and either record
without eta. Both equal and distinct declared endpoints worked for
copatterns. An ordinary interval function, a wrong field boundary
and two wrong right endpoints failed. A transport wrapper compared
successfully and a constant function failed. The safe `unify.agda`
specification passed Agda double checking and all four evaluators
(1,035 definitions). The native suites passed 217 unification cases,
96 metavariable cases and one differential case.

## Equal-output measurements

Use `/usr/bin/time -l ag2o check --jobs 1 --eval-mode reference --diagnostics compact`.
For each workload run one warmup pair followed by
[eight alternating pairs](pairs.csv), starting the measured pairs
with the candidate. Compare the complete check output on each run.

- For equiv append `--include ROOT ROOT/Cubical/Foundations/Equiv.agda`.
  Both reported 136 definitions.
- For packed_pair append `--safe` and pass Wide.agda eight times.
  Repeat the final four lines with suffixes 0 through 127 on both
  value and β. The constraint selects one field of a packed argument,
  which both builds already solve. Both reported 262 definitions per
  operand. Agda 2.8.0 also accepted this file with
  `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

record R : Set where
  constructor pair
  field left right : Nat
open R using (left; right)
P = Σ Nat (λ _ → Nat)

pick : (back : P → Nat) → ((x : R) → back (left x , right x) ≡ right x) → Nat
pick back _ = back (2 , 3)

value0 : Nat
value0 = pick _ (λ _ → refl)
β0 : value0 ≡ 3
β0 = refl
```

| Workload | Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| packed_pair | initial | 0.04 | 0.03 | 21,766,144 | 409,871,777.5 |
| packed_pair | saturate | 0.04 | 0.03 | 21,422,080 | 409,623,984 |
| equiv | initial | 0.07 | 0.06 | 26,935,296 | 566,874,546 |
| equiv | saturate | 0.07 | 0.06 | 26,992,640 | 567,346,517.5 |

Wall and user medians were unchanged at timer resolution. Median
instructions decreased 0.06% on the packed example and increased 0.08%
on Equiv, where median peak RSS also increased 56 KiB.
