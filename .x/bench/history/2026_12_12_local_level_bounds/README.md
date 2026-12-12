# Local universe bounds

Compare `dd2d1c5d` with [decision 0854](../../../decisions/0854_local_level_bounds.md)
on macOS arm64 using OxCaml 5.4.0+ox. Repeat `test` under 80
distinct names. The first equality gives the solver a bound and
the second supplies the solution on both builds.

```agda
{-# OPTIONS --safe #-}
open import Agda.Primitive
open import Agda.Builtin.Equality

meet : (i j : Level) → (i ⊔ j) ≡ i → j ≡ i → Level
meet i j _ _ = j

test : (i : Level) → Level
test i = meet i _ refl refl
```

Agda 2.8.0 accepts the repeated input with double checking. Each
fresh process runs `agx check --safe --jobs 1` on 24 copies of its
path. Both builds report 81 definitions per input. Record medians
from `/usr/bin/time -lp` over nine alternating pairs after one warmup.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.06 | 0.03 | 20725760 | 557280863 |
| Local bounds | 0.06 | 0.03 | 20807680 | 556111958 |

Peak RSS rose by 80 KiB. Both times were unchanged at the timer
resolution. The newly accepted Cubical modules differ in outcome
and are excluded from this comparison.
