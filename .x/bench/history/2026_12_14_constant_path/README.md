# Constant families over path applications

The type of `cong` contains the family `λ i → B (p i)`. For `cong fst`
on an ordinary product, solving `B` gives a function that ignores its
argument. The evaluator can then skip the path application. This example
doubles the work of evaluating a path at an interior point with each
successor of the argument to `repeat`.

Save this input as `unused_cong.agda`.

```agda
{-# OPTIONS --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness #-}
module unused_cong where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (Nat; zero; suc)

repeat : {A : Type} {x y : A} → Nat → x ≡ y → x ≡ y
repeat zero p i = p i
repeat (suc n) p i = repeat n (repeat n p) i

project : {A B : Type} {x y : Σ[ _ ∈ A ] B} (p : x ≡ y) → fst x ≡ fst y
project p = cong fst (repeat 13 p)
```

Use [Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f)
as `ROOT`. Compare 4b02ab35 with the same revision plus only the
constant-family change. With the pinned compiler on an Apple M2 Max,
run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact --include ROOT unused_cong.agda`
in reference mode. Warm up both builds once, then alternate their order
over [eight pairs](pairs.csv). Other checks ran concurrently.

All outputs agreed on two definitions. The table gives medians. Retired
instructions fell by 57.2% and peak RSS by 50.3%. The timer reports
hundredths of a second on this short input.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 4b02ab35 | 0.05 | 0.04 | 42,754,048 | 461,227,265 |
| Constant family | 0.02 | 0.02 | 21,266,432 | 197,300,688.5 |

Agda 2.8.0 also accepted the example. Swapping the endpoints in the
signature to `fst y ≡ fst x` caused all three checkers to reject the
body at line 12, column 13. Increasing the argument of `repeat` to
14 exhausted the default resource budget on 4b02ab35. The changed
build checked both definitions.

## Smash product

Take the first 196 lines of `Cubical/HITs/SmashProduct/Base.agda`,
rename the module to `smash_prefix`, and prepend the options above.
Use the same command with `smash_prefix.agda`. Both builds checked
60 definitions with identical output. In [one pair](prefix.csv) the
changed build took longer (19.86 versus 17.50 seconds wall time),
with less than 0.01% more instructions and 416 KiB less peak RSS.
This prefix ends before the expensive use of `cong fst`.

The original module exhausted the default budget on 4b02ab35. The
changed build reached the higher inductive constructor at line 340,
column 5, where it reported an unsupported path constructor after
17.91 seconds with 1,712,816,128 bytes peak RSS. The module remains
unchecked. All modified controls are excluded from library coverage.
