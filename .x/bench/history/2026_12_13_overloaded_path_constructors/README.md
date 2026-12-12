# Overloaded path constructors

Both builds include the named field module changes from `93dc93fe`
on `77cc4493`. The candidate also looks through path families. Compare
the following safe Cubical module, with signatures and clauses repeated
from `test1` through `test256`. The different field types let the old
build pick the same constructor by its argument.

```agda
{-# OPTIONS --safe --cubical #-}
module Control where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
data X : Set where
  xl xr : Nat → X
  edge : (n : Nat) → xl n ≡ xr n
data Y : Set where
  yl yr : Bool → Y
  edge : (b : Bool) → yl b ≡ yr b
test1 : (n : Nat) → xl n ≡ xr n
test1 n = edge n
```

Run the workspace OxCaml build of `agx check --safe --jobs 1` with
the file repeated 12 times per fresh process. All summaries match byte
for byte, with 264 definitions per file. After one warmup pair, alternate
build order across nine pairs measured by macOS `/usr/bin/time -lp`.
See [raw measurements](control.csv).

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.09 | 0.09 |
| User seconds | 0.07 | 0.07 |
| Peak RSS bytes | 23,117,824 | 23,248,896 |
| Instructions | 823,384,663 | 833,523,082 |

The extra path inspection cost 1.2% more instructions in this workload.
Peak RSS rose 128 KiB. Elapsed and user time were unchanged at timer
resolution.
