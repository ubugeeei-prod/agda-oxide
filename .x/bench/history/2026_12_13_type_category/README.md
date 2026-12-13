# Type categories and sheafification

The [previous 737](../2026_12_13_presheaf_maps/README.md) plus
these two originals give at least 739 of 1,257 Cubical f92da774
modules (58.79%). Agda 2.8.0 checked the sources with the library
options. A module importing both passed in reference, native,
projection and cached modes in Ag2O.

| Original path | Definitions |
| --- | ---: |
| Cubical/Categories/TypesOfCategories/TypeCategory.agda | 92 |
| Cubical/Categories/Site/Sheafification/Base.agda | 35 |

Use `ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/PATH`.
The first module needs [mapped paths](../../../decisions/1132_mapped_paths.md)
and [postponement of local helpers](../../../decisions/1133_local_path_helpers.md).
The second needs [projected indices](../../../decisions/1134_projected_indices.md)
and [positivity of partial predicates](../../../decisions/1135_partial_predicates.md).
The next module, Sheafification.ElimProp, stops at termination checking.

## Control with an explicit path and a fixed index

Keep the imports and records once. Repeat the pair of modules below
96 times with suffixes 0 through 95 on M and L.

```agda
{-# OPTIONS --safe --cubical #-}
module Bound where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
record Patch : Set where
  field object : Bool
record Coverage : Set where
  no-eta-equality
  field covers : Bool → Σ Bool (λ _ → Bool → Σ Bool (λ _ → Bool → Patch))
module M (A : Set) (x y : A) (g : A → A → A) (P : (I → Set) → Set) where
  D : A → Set
  D a = (z : A) → z ≡ a
  test : ({p : g x x ≡ g x y} → P (λ i → D (p i))) →
         (q : (λ (_ : A) → x) ≡ (λ _ → y)) → P (λ i → D (g x (q i x)))
  test use q = use {p = λ i → g x (q i x)}

module L (J : Coverage) where
  index : Bool → Bool → Bool → Bool
  index c d i = i
  data T : Bool → Set where
    pt : (x : Bool) → T x
    line : (c d : Bool) (p : Σ ((j : Bool) → T (index c d j)) (λ _ → Bool)) (i : Bool)
         → pt (index c d i) ≡ pt i
```

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Bound.agda`
on Apple Silicon with the pinned compiler. Alternate binary order for
[eight pairs](pairs.csv) with other checks running concurrently.
Every run prints the same 582 definitions. Median retired instructions
increased by 0.017% and peak RSS by 64 KiB.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| faf453db | 0.04 | 0.03 | 22,757,376 | 287,446,773.5 |
| Combined changes | 0.04 | 0.03 | 22,822,912 | 287,495,248.5 |
