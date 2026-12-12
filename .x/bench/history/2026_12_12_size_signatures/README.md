# Signature sizes in delayed results

Compare `26dcda41` with [decision 0812](../../../decisions/0812_size_signatures.md)
using pinned OxCaml 5.4.0+ox, Dune development builds on Darwin arm64.
Specify the thunk and result indices explicitly so both builds complete.
Use `size_bench.agda` below and repeat the final three lines with suffixes
0 through 31. Agda 2.8.0 accepted the source with double checking.

Each fresh `agx check --jobs 1` process received 16 copies of the path
and reported 41 definitions for each copy. Alternate build order, discard
one warm-up pair and record nine pairs with `/usr/bin/time -lp`.

Median wall and user times stayed at 0.07 s and 0.05 s. Median peak
RSS grew from 20,627,456 to 20,725,760 bytes. Median retired instructions
changed from 631,552,661 to 631,375,224 (−0.03%). Other jobs ran
concurrently. [Raw pairs](samples.csv)

```agda
{-# OPTIONS --erasure --sized-types --no-projection-like #-}
module size_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Size
record Thunk (F : @0 Size → Set) (@0 i : Size) : Set where
  coinductive
  field force : {@0 j : Size< i} → F j
open Thunk
private variable
  a : Set
  x y : a
  @0 i : Size
data Delay (a : Set) (@0 i : Size) : Set where
  now : a → Delay a i
  later : Thunk (Delay a) i → Delay a i
data HasResult (x : a) : Delay a i → Set where
  now : HasResult x (now x)
  later : {y : Thunk (Delay a) ∞} → HasResult x (y .force) → HasResult x (later y)
runDelay0 : {@0 x : a} (y : Delay a ∞) → @0 HasResult x {i = ∞} y → a
runDelay0 (now x) now = x
runDelay0 (later y) (later p) = runDelay0 (y .force) p
```
