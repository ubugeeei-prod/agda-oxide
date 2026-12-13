# The universal property of sheafification

These modules and the [previous 740](../2026_12_13_projected_descent/README.md)
bring Cubical f92da774 to at least 742 of 1,257 (59.03%).
Agda 2.8.0 checked both original files. Ag2O checked both originals individually.
A module importing both passed in reference, native, projection
and cached modes.

| Original path | Definitions |
| --- | ---: |
| Cubical/Categories/Site/Sheafification/UniversalProperty.agda | 61 |
| Cubical/Categories/Site/Sheafification.agda | 0 |

The second file publicly imports the base, eliminator and universal
property. Run `ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/PATH`.
See [the argument and endpoint checks](../../../decisions/1137_path_field_arguments.md).

## Control with variable endpoints

Repeat the last three lines with suffixes 0 through 127 on every
occurrence of `rec`.

```agda
{-# OPTIONS --safe --cubical #-}
module Control564 where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
data D : Set where
  pt : D
  hub : {x y : D} → (Bool → x ≡ y) → x ≡ y
rec : D → Bool
rec pt = true
rec (hub p i) = rec (p false i)
```

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Control564.agda`
on Apple Silicon with the pinned compiler. Warm both builds and
alternate their order for [eight pairs](pairs.csv). All outputs
agree on 131 definitions. Other checks ran concurrently. Median
retired instructions differ by less than 0.1%. Peak RSS increased
by 72 KiB.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| adefcf10 | 0.02 | 0.01 | 18,579,456 | 154,556,266.5 |
| Applied path fields | 0.02 | 0.01 | 18,653,184 | 154,424,193 |
