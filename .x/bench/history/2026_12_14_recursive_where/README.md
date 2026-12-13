# Scope capture in local pattern lambdas

Compare `d8765cfa` with two ways of introducing a local helper before
checking a pattern lambda. The first inserts a signature for every lone
local pattern lambda. The second keeps direct inference if an ordinary
name never appears in the body. The input exercises this existing case
because recursive examples fail on the baseline.

Use `Locals.agda` with the definition repeated for `add0` through
`add159`. Agda 2.8.0 accepts it with `--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module Locals where
open import Agda.Builtin.Nat using (Nat; zero; suc)
add0 : Nat → Nat → Nat
add0 k = go where go = λ where
  zero → k
  (suc n) → suc n
```

Build with OxCaml 5.4.0+ox on macOS arm64. Pass this file twelve times to
one `ag2o check --safe --jobs 1` process. Compare stdout byte for byte,
including all twelve reports of 480 definitions. Measure the full process
with `/usr/bin/time -lp`. Each trial alternates the launch order within
pairs. Exclude warmup pair 0 and report medians for pairs 1–9 in
[the samples](samples.csv).

| Trial | Build | Wall (s) | User (s) | System (s) | Peak RSS (bytes) |
| --- | --- | ---: | ---: | ---: | ---: |
| All | Before | 0.10 | 0.07 | 0.01 | 22,642,688 |
| All | After | 0.11 | 0.08 | 0.02 | 23,904,256 |
| Filtered | Before | 0.11 | 0.08 | 0.02 | 23,019,520 |
| Filtered | After | 0.11 | 0.08 | 0.02 | 23,314,432 |

Keep the filtered version. Its median timings match its paired baseline
at timer resolution and the peak RSS median increased by 1.3%. The
baseline itself varied across trials, limiting timing precision.
