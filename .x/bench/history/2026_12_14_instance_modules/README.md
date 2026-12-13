# Registering instances in declaration order

Compare `a18f6fcb` and the instance registration change with OxCaml
5.4.0+ox on macOS arm64. The two checkers accept the same input. Use
`Instances.agda` with the block starting at `module Group0` repeated for
each name from `Group0` through `Group149`. This exercises section entry
and both explicit and inferred instance types. Agda 2.8.0 accepts it with
`--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module Instances where
open import Agda.Builtin.Nat using (Nat; zero)
module Group0 where
  data Wrap : Set where
    wrap : Nat → Wrap
  instance
    n : Nat
    n = zero
    result = wrap n
```

Pass the file twelve times to one `ag2o check --safe --jobs 1` process
and measure the full invocation with `/usr/bin/time -lp`. Each run
produced byte-identical output with twelve reports of 600 definitions.
Alternate the order within pairs. Discard warmup pair 0 and take medians
over pairs 1–9 in [the samples](samples.csv).

| Build | Wall (s) | User (s) | System (s) | Peak RSS (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.06 | 0.05 | 0.01 | 22,986,752 |
| After | 0.06 | 0.05 | 0.01 | 22,429,696 |

The time medians agree at timer resolution. The RSS ranges overlap.
The newly accepted sources have no comparable baseline timing because
the earlier checker rejected their nested modules.
