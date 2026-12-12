# Square constructor control

Compare the development build at `0fd54d9f` with the same checkout plus
[decision 0824](../../../decisions/0824_square_constructors.md), on
Darwin arm64 with OxCaml 5.4.0+ox. A newly accepted square changes the
verdict, so measure a common path through constructor checking and case
splitting. Begin `Control.agda` with the following header.

```agda
{-# OPTIONS --safe --cubical #-}
module Control where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool
```

Append 64 copies of this block, replacing each numeric suffix with the
same number from 1 through 64 in each copy.

```agda
data T1 : Set where
  base1 : T1
  loop1 : base1 ≡ base1
read1 : T1 → Bool
read1 base1 = true
read1 (loop1 i) = true
```

Agda 2.8.0 accepted the module. Each fresh `agx check --jobs 1 --safe`
received the same file twelve times and returned byte-identical output
with 256 definitions per input. Discard one warm-up pair, alternate
build order, and record nine pairs with `/usr/bin/time -lp`.
[Raw measurements](control.csv) give these medians.

| Measure | Before | After |
|---|---:|---:|
| Wall seconds | 0.05 | 0.05 |
| User CPU seconds | 0.03 | 0.03 |
| Peak RSS bytes | 20,692,992 | 20,840,448 |
| Retired instructions | 464,086,662 | 464,523,163 |

The additional checks cost 0.09% more instructions on this control.
The small RSS increase falls within the spread of the baseline samples.
Wall time resolution is 0.01 seconds.
