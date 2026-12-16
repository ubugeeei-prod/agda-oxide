# Inference of eta-expanded record arguments

[Decision 2280](../../../decisions/2280_record_arguments.md) lets the
reference checker finish the 93 declarations in Cubical.Algebra.Group.ZAction
at 108 million steps. With 104 million or the default 100 million, it
exhausted its budget. Before the change, even 140 million steps left
unsolved arguments at line 607. No new root is counted here.

Compare 73b17dc54 (`zbhead`) with that revision plus the change to
record inference (`kclean`) on the shared M5 Pro with OxCaml 5.4.0+ox.
The [12 fresh process runs](runs.tsv) use the default reference mode
and budget, one worker and the [ABBA protocol](../2026_12_16_group_path/README.md).
Mean changes per input follow. Each output matched byte for byte.
The longer runs used more CPU and elapsed time. Both builds encountered
contention, with baseline IntMod wall times of 15.05 and 21.03 seconds.

| Input | Instructions | Peak RSS | User CPU | Wall |
| --- | ---: | ---: | ---: | ---: |
| K4 | −0.31% | −0.03% | −0.66% | −4.91% |
| mod (IntMod) | +0.11% | −0.10% | +1.97% | +3.60% |
| full (GroupPath) | −0.01% | −0.02% | +3.70% | +3.31% |

For K4, use the following file and include its directory and Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. Remove both named implicit
arguments on the last line to reproduce the old inference failure.
Agda 2.8.0 accepted both forms.

```agda
{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module K4 where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

module _ (G H : Group₀) (g : GroupHom G H) (x : fst G) where
  p : isProp (isInKer g x)
  p = isPropIsInKer {G = G} {H = H} _ _
```
