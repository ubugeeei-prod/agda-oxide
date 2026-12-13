# Sequential colimit eliminators

[Constructor composition and indexed payload transport](../../../decisions/1153_sequential_colimit.md)
let all four evaluators check the 154 definitions of
`Cubical/HITs/SequentialColimit/Properties.agda` at f92da774.
Use `ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include ROOT ROOT/Cubical/HITs/SequentialColimit/Properties.agda`
with the checkout as ROOT. The composition change alone advances the
first error from 117:88 to 469:37.

The public import `Cubical/HITs/SequentialColimit.agda` also passed.
We checked both modules and the [previous 759](../2026_12_14_blocked_calls/README.md)
again using separate invocations and the default limits. This gives
761 confirmed modules of 1,257 (60.54%).

Agda 2.8.0 checked the original with package flags and a second copy
with `{-# OPTIONS --double-check #-}` added to the target. Agda
`--safe --double-check --no-libraries` and all four evaluator modes
agreed on 13 reduced checks including anonymous and named walls,
changed and opaque loops on each edge, an incompatible base, a
changed index and an omitted transport. The adjacent specification
also checked in all four modes.

## Equal-output comparison

Use Wide.agda below with the last six lines repeated for suffixes 0
through 31 on comp and move. Each equality compares identical expressions
so both versions check the input even when they reach different normal
forms. Agda accepted it with `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --cubical #-}
module Wide where
open import Agda.Primitive.Cubical renaming (primHComp to hcomp; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

join : {x : Nat} → x ≡ x → x ≡ x → x ≡ x → x ≡ x
join p q r i = hcomp (λ { j (i = i0) → p j ; j (i = i1) → r j }) (q i)
step : {x : Nat} → x ≡ x → suc x ≡ suc x
step p i = suc (p i)
open import Agda.Primitive using (Level; lsuc)
record Family (ℓ : Level) : Set (lsuc ℓ) where
  field at : Nat → Set ℓ
open Family
data Pack {ℓ : Level} (X : Family ℓ) : Set ℓ where
  inj : {n : Nat} → at X n → Pack X
comp0 : {x : Nat} (p q r : x ≡ x) (i : I)
     → join (step p) (step q) (step r) i ≡ join (step p) (step q) (step r) i
comp0 p q r i j = join (step p) (step q) (step r) i
move0 : ∀ {ℓ} (X : Family ℓ) (n : Nat) (x : at X n)
     → primTransp (λ _ → Pack X) i0 (inj {n = n} x) ≡ primTransp (λ _ → Pack X) i0 (inj {n = n} x)
move0 X n x i = primTransp (λ _ → Pack X) i0 (inj {n = n} x)
```

On Apple Silicon with the pinned compiler, pass Wide.agda 16 times to
each fresh process running
`/usr/bin/time -l ag2o check --safe --jobs 1 --eval-mode reference --diagnostics compact`.
Both builds checked 71 definitions per operand. One warmup pair preceded
[eight measured pairs](pairs.csv) alternating order starting with test649.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| test648 | 0.14 | 0.13 | 24,264,704 | 1,347,133,306.5 |
| test649 | 0.15 | 0.13 | 24,412,160 | 1,387,311,125 |

Median retired instructions rose 2.98% and peak RSS rose 144 KiB on this
repeated workload. User time was unchanged and wall time rose one timer
increment. These measurements cover the two constructor reductions.
The combined replay also retains face and type blockers when the
successor rule cannot apply.
