# Limit collisions in long erasure checks

Release A (8d46ebb3e) and B (the [change](../../../decisions/3315_long_erasure_walks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1975 and 1.2125 seconds
of user CPU. Maximum resident sizes were 203702272 and 203341824
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9375
and 2.1800 seconds with peak resident sizes of 275628032 and 272777216 bytes.

In the [Substitution repeat](substitution_repeat.tsv), CPU rose from
1.1500 to 1.2550 seconds and peak RSS from 202801152 to 203309056
bytes. In the [Function-universe repeat](function_universe_repeat.tsv),
CPU fell from 2.3475 to 2.1375 seconds and peak RSS rose from 272957440
to 273334272 bytes. Mean instruction counts changed by less than 0.2%
in the initial and repeated series. Elapsed and CPU times varied
under concurrent load. Both repeats preserved the outputs.

The [Univalence-axiom control](uni.tsv) preserved all eight outputs.
Mean user CPU fell from 6.3625 to 5.6950 seconds while peak RSS rose
from 449265664 to 454967296 bytes. A threshold of 65536 reduced
instructions on that workload more but also increased instructions
on Function-universe by 1.0% and peak RSS by over 6 MiB.

For [alternating pairs](grow.tsv) at depth 22, mean user CPU fell
from 0.4350 to 0.1425 seconds and mean instructions from 5.92 billion
to 2.03 billion. Peak RSS rose from 25034752 to 25067520 bytes.
The eight outputs agreed on eight definitions.

```agda
{-# OPTIONS --erasure --without-K #-}
module Grow where
postulate
  @0 hidden : Set
  Base Other : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X

grow : (Set → Set → Set) → Set → Set → Set
grow f X Y = f (Pair X Y) (Pair Y X)

test : P (Pair (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (grow (Pair)))))))))))))))))))))) Base Other) Base)
test = infer
```
