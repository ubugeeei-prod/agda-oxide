# Checking a pattern lambda after a local import

Compare `d8765cfa` plus the recursive helper change from
[1209](../../../decisions/1209_recursive_where.md) with the same build
after moving helper declaration to its source position. OxCaml 5.4.0+ox
on macOS arm64. The workload uses a nonrecursive helper because the
baseline rejects recursion after an import.

Use `OpenLocals.agda` with the definition repeated for `add0` through
`add159`. Agda 2.8.0 checks the source with `--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module OpenLocals where
open import Agda.Builtin.Nat using (Nat; zero; suc)
add0 : Nat → Nat → Nat
add0 k = go where
  open import Agda.Builtin.Nat using () renaming (suc to next)
  go = λ where
    zero → k
    (suc n) → next n
```

Give the same path twelve times to `ag2o check --safe --jobs 1` and
measure the whole invocation using `/usr/bin/time -lp`. All runs
produced byte-identical output with twelve reports of 480 definitions.
Alternate the run order in pairs, discard warmup pair 0 and take medians
over pairs 1–9 in [the samples](samples.csv).

| Build | Wall (s) | User (s) | System (s) | Peak RSS (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.12 | 0.09 | 0.02 | 24,625,152 |
| After | 0.12 | 0.09 | 0.02 | 24,477,696 |

Median times agree at timer resolution. Peak RSS ranges overlap.
