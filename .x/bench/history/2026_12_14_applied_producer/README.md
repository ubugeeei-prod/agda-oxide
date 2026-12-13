# Applied producers in dependent composition

Compare ag2o792 (initial) with the same c9b16211 plus decision 1211
baseline and the planner change in
[decision 1212](../../../decisions/1212_applied_producer.md) (applied).
Use macOS arm64, OxCaml 5.4.0+ox and
`dune build -j 2 agda-oxide/bin/agx.exe`.

## Compatibility

Use standard_library 2a5a0dec, standard_library_classes a21d7b5e
and standard_library_meta e0a5dd0f. From the common parent, run
`ag2o check --jobs 1 --diagnostics compact --include standard_library/src --include standard_library_classes --include standard_library_meta standard_library_meta/Reflection/TCI.agda`.
The initial build stopped at 70:45 with the consumer's level and type
in place of the two term domains. The candidate checked all 36
definitions at default limits.

With the same three directories supplied via `-i`, Agda 2.8.0
`--no-libraries --double-check` stopped before TCI in the imported
Class/Functor/Core.agda at 31:32 with a dependency-order error.

Agda 2.8.0 with `--no-libraries --double-check` and all four ag2o
evaluators agreed on three positives and four negatives. They accepted
a lifted sum, its explicit consumer lambda and a lifted first projection.
They rejected two wrong result types, a wrong second input and a
swapped computation. A separate anonymous producer accepted by Agda
still fails in both ag2o builds. The safe `heads.agda` specification
passed double checking and the reference, cached, native and projection
evaluators (204 definitions). All 66 native head cases and both
differential cases passed.

## Equal-output workload

Use the following Wide.agda with the last four lines
repeated with suffixes 0 through 127 on test and β.
Both orders can solve this indexed consumer. Agda accepted the
workload with `--safe --double-check --no-libraries`.

```agda
{-# OPTIONS --safe --without-K #-}
module Wide where
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

_then_ : ∀ {a b c d} {A : Set a} {D : A → Set d}
    {B : (x : A) → D x → Set b}
    {C : {x : A} {y : D x} → B x y → Set c} →
    ({x : A} {y : D x} (z : B x y) → C z) →
    (g : (x : A) (y : D x) → B x y) →
    ((x : A) (y : D x) → C (g x y))
(f then g) x y = f (g x y)

data Box (m n : ℕ) : Set where
  box : ℕ → Box m n

wrap : ∀ {m n} → Box m n → Box m n
wrap x = x

lift : (ℕ → ℕ → ℕ) → (m n : ℕ) → Box m n
lift f m n = box (f m n)

first : ℕ → ℕ → ℕ
first x y = x

test0 : (m n : ℕ) → Box m n
test0 = wrap then lift first
β0 : test0 3 5 ≡ box 3
β0 = refl
```

Pass Wide.agda eight times per invocation of
`/usr/bin/time -l ag2o check --jobs 1 --eval-mode reference --diagnostics compact --safe`.
Both builds reported 262 definitions per operand. One warmup pair
preceded [eight measured pairs](pairs.csv), alternating order and
starting the measured runs with the candidate.

| Build | Median wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| initial | 0.10 | 0.07 | 22,691,840 | 639,700,339 |
| applied | 0.11 | 0.08 | 22,478,848 | 668,666,742 |

Median retired instructions rose 4.53%. Median wall and user time
each increased 0.01 s. Median peak RSS decreased 208 KiB. This
synthetic case repeatedly exercises the changed ordering. The original
module previously stopped early, so it provides no equal-output timing.
