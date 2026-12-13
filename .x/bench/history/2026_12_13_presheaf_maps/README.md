# Presheaf maps and sheaves

[734 earlier modules](../2026_12_13_function_lines/README.md)
and the following originals give at least 737 of 1,257 modules
(58.63%) on Cubical f92da774. Agda 2.8.0 and Ag2O checked each
original with the library options. A module importing all three
passed in reference, native, projection and cached modes.

| Path | Definitions |
| --- | ---: |
| Cubical/Categories/Presheaf/Morphism.agda | 21 |
| Cubical/Categories/Presheaf.agda | 0 |
| Cubical/Categories/Site/Sheaf.agda | 42 |

Use `ag2o check --jobs 1 --include ROOT --diagnostics compact ROOT/PATH`.
Sheafification.Base stops at a path constructor on line 91.
TypeCategory reaches an unresolved implicit argument on line 106.

## Control with an explicit carrier

Use the following file, repeating the two test lines with suffixes
0 through 255.

```agda
{-# OPTIONS --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
record Box : Set₁ where
  field A : Set
open Box
postulate
  P R : Nat → Box → Set
  mk : {n : Nat} {B : Box} → (A B → Nat) → P n B
  total : {n : Nat} {B : Box} → P n B → R n B
x : Box
x .A = zero ≡ zero
test0 : R zero x
test0 = total {n = zero} {B = x} (mk λ p → p i0)
```

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact Demo.agda`
on Apple Silicon with the pinned compiler. Warm both binaries once
and alternate order for [eight pairs](pairs.csv). All outputs agree
on 265 definitions. Other checks ran concurrently. Median retired
instructions differ by less than 0.02%.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| d8d54dbc | 0.02 | 0.01 | 19,333,120 | 179,612,652 |
| [Plan the final operand](../../../decisions/1130_presheaf_arguments.md) | 0.02 | 0.01 | 19,333,120 | 179,589,092 |
