# Numerals and successors in Nat compositions

[Decision 1285](../../../decisions/1285_literal_walls.md) · [Samples](control.csv) · [Two-walk samples](two_walks.csv)

The rule restores the 810 checked paths of the
[previous run](../2026_12_14_composition_carrier/checked.txt) on
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
A first version that only returned literal bases failed three of them:
`Cubical.HITs.James.Inductive.Base`, `Cubical.HITs.SequentialColimit`
and its `Properties`. Peeling successors over any system fixed all
three. `Cubical.Experiments.ZCohomologyOld.Properties` still stops at
206:34 on a different transport.

```sh
ag2o check --jobs 1 --diagnostics compact --include "$ROOT" "$ROOT/$FILE"
```

## Equal-output controls

Compare native OxCaml 5.4.0+ox release binaries at `805add33` before
and after the evaluator change on arm64 macOS. Machine load stayed
near 10, so the table reports retired instructions and peak memory
from `/usr/bin/time -lp` rather than elapsed time. Warm each binary
once, then run four alternating pairs of
`ag2o check --jobs 1 --diagnostics compact FILE`.

Both controls start with

```agda
{-# OPTIONS --safe --cubical #-}
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
join : {x : Nat} → x ≡ x → x ≡ x → x ≡ x → x ≡ x
join p q r i = hcomp (λ { j (i = i0) → p j ; j (i = i1) → r j }) (q i)
four : 4 ≡ 4
four _ = 4
data T : Nat → Set where
  t : (n : Nat) → T (suc n)
```

Stuck adds `testN : (s : 4 ≡ 4) (i : I) → T (suc (join s four four i))`
with `testN s i = t _` for N from 0 to 383. Every composition has a
literal base and an arbitrary loop on one wall, so the new walk runs
and fails. Both builds accept it with identical output. Reduced instead
uses `testN : (i : I) → T (join four four four i)`. The previous build
rejects it, so it only compares the two implementations of the rule.
Agda 2.8.0 accepts both files.

| Control | Build | Median instructions | Median peak memory bytes |
| --- | --- | ---: | ---: |
| Stuck | before | 194,495,546.5 | 16,236,952 |
| Stuck | after, one walk | 202,765,708.5 | 16,056,728 |
| Stuck | after, two walks | 226,540,786 | 16,327,064 |
| Reduced | after, one walk | 153,005,302.5 | 15,049,112 |
| Reduced | after, two walks | 162,301,428.5 | 15,049,100 |

The first implementation walked the walls once for the literal rule
and again for the successor rule. It retired 16.67% more instructions
than the previous build on Stuck. A single walk that tracks both
outcomes and stops at the first leaf that rules out both reduced that
to 4.25%. It was 5.73% cheaper on Reduced. The remaining cost is
opening a fresh coordinate and reading one leaf on every evaluation
of a stuck composition with a numeral base.
