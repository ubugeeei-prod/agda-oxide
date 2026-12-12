# Checking a partially typed local function

Compare `938314be` with [decision 0861](../../../decisions/0861_where_function_arguments.md)
on macOS arm64 with OxCaml 5.4.0+ox. Repeat `advance` under 100
different names. Its explicit argument type lets both builds
check the same local definitions and surrounding applications.

```agda
{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat

apply : {A : Set} → (A → A) → A → A
apply f a = f a

advance : Nat → Nat
advance x = apply step x
  where
  step : Nat → _
  step a = suc a
```

Agda 2.8.0 accepts the repeated workload with double checking.
Each fresh process checks 24 copies of the input path with
`agx check --safe --jobs 1`. Both versions report 201 definitions
per copy. These are medians from `/usr/bin/time -lp` over nine
alternating pairs after a warmup pair.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.09 | 0.07 | 21905408 | 899161117 |
| Local retry | 0.09 | 0.07 | 22315008 | 896718053 |

Peak RSS increased by 400 KiB. Times remained unchanged at this
resolution. The newly accepted roots change the outcome and are
excluded from the timing comparison.
