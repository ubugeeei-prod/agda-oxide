# Descent through a projected function

Add `Cubical/Categories/Site/Sheafification/ElimProp.agda` to the
[previous 739 modules](../2026_12_13_type_category/README.md).
This gives at least 740 of 1,257 (58.87%) on Cubical f92da774.
Agda 2.8.0 accepts the original. Ag2O checks 41 definitions in
reference, native, projection and cached modes with
`ag2o check --jobs 1 --include ROOT --eval-mode MODE ROOT/PATH`.
The next termination failure is in UniversalProperty at line 81.

## Control with a pair pattern

Repeat the last three lines with suffixes 0 through 191 on every
occurrence of `walk`.

```agda
{-# OPTIONS --safe --cubical #-}
module Control560 where
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
data Tree : Set where
  leaf : Tree
  node : Σ (Bool → Tree) (λ _ → Bool) → Tree
walk : Tree → Bool
walk leaf = true
walk (node (f , b)) = walk (f false)
```

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Control560.agda`
on Apple Silicon with the pinned compiler. Warm both builds, then
alternate order for [eight pairs](pairs.csv). All runs check 195
definitions with identical output. Retired instructions differ by
less than 0.04%. Peak RSS increases by 16 KiB. Other checks ran
concurrently and timings are near the clock resolution.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 36d29ed0 | 0.015 | 0.01 | 18,489,344 | 163,085,870 |
| [Projected functions](../../../decisions/1136_projected_descent.md) | 0.020 | 0.01 | 18,505,728 | 163,032,634 |
