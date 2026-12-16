# Generalized point and path sorts

[Decision 2164](../../../decisions/2164_generalized_path_sorts.md)

Agda 2.8.0 accepted Cubical Mini `fba95bc9622375fa5920851f13e7492f1adaf36e`
with `agda --no-default-libraries src/Foundations/Base.agda`.
Run `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src src/Foundations/Base.agda`
with package flags and default budgets. Reference, cached, native
and projection all moved from the warning at 25:3 on `0339ea43` to
a blocked projection at 63:19 on `86d6c779`. No coverage gain is claimed.

Use the [named points and paths case](../../../../agda-oxide/semantics/elab/declarations/declaration_blocks_test.ml)
with a matching module declaration. In all four modes and with
`agda --double-check --no-libraries` the path passed with distinct
and with repeated endpoints. A bare underscore for the path type
raised `CantGeneralizeOverSorts` under `-Werror` in Agda and hit the
undecided warning guard in Ag2O. A constant path returning the wrong
endpoint and a path from `true` to `zero` failed on both systems.
Native declarations, generalization and elaboration passed 67, 41
and 135 cases respectively plus four differentials.

## Equal results

With OxCaml 5.4.0+ox, warm both executables on the standalone positive
case. For the timed run omit fatal warnings so both check 320 definitions.
Repeat the `pN` line for N from 0 through 319, then repeat the two lines
for `holdN` over the same range.

```agda
{-# OPTIONS --safe --erased-cubical #-}
module cost_points where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to _＝_)
private variable
  ℓ : Level
  A : Set ℓ
  x y : A
  pN : x ＝ y
holdN : pN ＝ pN
holdN {pN = p} i = p
```

Use fresh processes with
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --eval-mode reference .tools/cost_points.agda`.

| Revision | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 0339ea43 | 0.02 | 0.02 | 23658496 | 246178232 |
| 86d6c779 | 0.02 | 0.02 | 23691264 | 246243550 |
| 86d6c779 | 0.02 | 0.02 | 23674880 | 246355097 |
| 0339ea43 | 0.02 | 0.02 | 23658496 | 245868973 |

Mean retired instructions increased 0.112% and mean peak RSS increased
0.104%. Wall time was unchanged at timer precision.
