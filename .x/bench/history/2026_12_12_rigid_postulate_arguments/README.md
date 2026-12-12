# Inference with competing instance heads

Compare `e191a10f` with [decision 0798](../../../decisions/0798_rigid_postulate_arguments.md)
using OxCaml 5.4.0+ox in the Dune development profile on Darwin arm64.
The successful control declares Map as a datatype so both builds check
the same calls. Import the builtin naturals renaming Nat to ℕ, booleans
and equality, and repeat the final two lines with suffixes 0 through 95.

```agda
open import Agda.Builtin.List
data Map (K A : Set) : Set where
record Foldable (T : Set → Set) : Set₁ where
  field test : {A : Set} → A → T A → Bool
open Foldable ⦃...⦄
instance
  list : Foldable List
  list = record { test = λ _ _ → true }
  table : {K : Set} → Foldable (Map K)
  table = record { test = λ _ _ → false }
ok0 : {K : Set} → K → List K → Bool
ok0 key items = test key items
```

Agda 2.8.0 accepted the source. Each `agx check --jobs 1` process
received 16 copies of the path and reported 103 definitions per copy.
Alternate build order, discard a warm-up pair and record nine pairs
with `/usr/bin/time -lp`.

Median wall and user times stayed at 0.07 s and 0.05 s. Median peak
RSS changed from 20,856,832 to 20,824,064 bytes. Median instructions
retired rose from 653,621,799 to 654,160,492 (+0.08%).
[Raw pairs](samples.csv)
