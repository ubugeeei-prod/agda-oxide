# Composition under two constructors

[Decision 2119](../../../decisions/2119_tagged_pair_composition.md)

At `87763129` the call to `SuspL→Susp⋀` in Cubical f92da774
`Cubical/HITs/Sn/Multiplication.agda` stays stuck on the nested
`hcomp` at 157:5. The isolated change `590f0a7e` exposes the mapped
composition under `suspFun`. All four modes report the same residual
mismatch at 157:5. Agda 2.8.0 accepts the original with
`agda --no-default-libraries Cubical/HITs/Sn/Multiplication.agda`
from the export root. The new reduction adds no package coverage.

## Check the inner split

Save this as `smash_box.agda` at the root of a scratch copy of the
Cubical export. Agda 2.8.0 accepts it with the same library settings.
The previous build fails at 21:12. All four candidate modes check
four definitions.

```agda
module smash_box where
open import Cubical.Foundations.Prelude using (I; _≡_; hcomp; comp)
open import Cubical.Foundations.Pointed using (Pointed)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; SuspL→Susp⋀)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma using (_,_)

P : Pointed _
P = Bool , true

f : Susp∙ Bool ⋀ P → Susp (P ⋀ P)
f = SuspL→Susp⋀ {A = P} {B = P}

left : I → Susp (P ⋀ P)
left i = f (inr (hcomp {φ = i} (λ j _ → merid true j) north , false))

test : (i : I) → left i ≡ comp (λ _ → Susp (P ⋀ P)) {φ = i}
                       (λ j _ → merid (inr (true , false)) j) north
test i _ = left i
```

Use a fresh process with default limits and `MODE` set to
`reference`, `cached`, `native` and `projection`.

```sh
ag2o check --jobs 1 --eval-mode "$MODE" --diagnostics compact \
  --include "$ROOT" "$ROOT/smash_box.agda"
```

The smaller source in `elab_composition_and_split_test.ml` uses
only builtins. Agda 2.8.0 with `--no-libraries --double-check` and
the four Ag2O modes accept the composition and reject each change
to the function, second field, wall or extent. They also reject
plain homogeneous composition and a generic second field. Native
tests passed 143 evaluator cases, 254 unifier cases, 128 elaborator
cases and the interval differential.

## Equal-output control

Use the positive builtin source through the definition of `left`
with `{-# OPTIONS --safe --cubical #-}` and `module cost_tagged where`.
Include `i0` in the primitive imports. Append the following two lines
320 times with distinct names `check0` through `check319` in place
of `checkN`. Both sides of the equality use the same expression.

```agda
  checkN : act f (tag (primHComp {φ = i} (λ j _ → edge x j) (l x) , y)) ≡ left
  checkN _ = left
```

Build with OxCaml 5.4.0+ox. Each fresh process ran
`/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference --diagnostics compact cost_tagged.agda`
and returned the same 328-definition summary.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 87763129 | 0.03 | 0.02 | 23805952 | 268485404 |
| 590f0a7e | 0.04 | 0.03 | 23461888 | 331907170 |
| 590f0a7e | 0.04 | 0.03 | 23527424 | 331956541 |
| 87763129 | 0.03 | 0.02 | 23740416 | 268218401 |

This workload repeatedly triggers the new reduction where the older
build compared stuck calls. Mean retired instructions rose 23.69%
and mean peak RSS fell 1.17%. The elapsed difference of 0.01 s equals the
reporting precision.
