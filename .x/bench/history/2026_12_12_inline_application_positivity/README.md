# Positivity through application combinators

Compare `e8189882` with decision 0870 on Darwin arm64, OxCaml
`5.4.0+ox`, Dune development profile. Use a recursive datatype in
function position so both versions can complete the same checks.
Agda 2.8.0 also accepts this workload.

Write `_build/trie_bench.agda` with this header and the group starting at
`data D0` repeated for suffixes 0 through 31. Replace every numeric suffix
in that group together.

```agda
module trie_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
apply : {A B : Set₁} → (A → B) → A → B
apply f x = f x
{-# INLINE apply #-}
data D0 (A : Set) : Set
Children0 : Set
data D0 A where
  node0 : Children0 → D0 A
Children0 = apply D0 ℕ
```

Use `/usr/bin/time -lp` on fresh `agx check --jobs 1` processes with
16 copies of the same path on each command line. Alternate execution
order and discard one warm-up pair. Every run exited successfully and
reported 97 definitions for all 16 inputs.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| User seconds | 0.02 | 0.02 |
| Maximum RSS in bytes | 20,692,992 | 20,561,920 |
| Retired instructions | 393,827,021 | 392,897,573 |

Pair 7 took 0.01 s longer after the change. Median elapsed time stayed
equal at this timer resolution. These results establish comparable work
on a common accepted input and do not establish a speedup.
