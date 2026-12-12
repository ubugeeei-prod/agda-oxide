# Nested lambda operand checking

Compare `e8189882` with [decision 0872](../../../decisions/0872_partial_application_lambdas.md)
using OxCaml 5.4.0+ox on macOS arm64. Use `Box`, `map` and `apply`
from `NestedLambda` in `heads.agda` with builtin naturals and
equality. Repeat this definition with 100 distinct names.

```agda
run : Box (Nat → Nat) → Box Nat
run q = apply (map (λ p → p zero)) q
```

The ordinary function input lets both builds infer the argument
type. Agda 2.8.0 accepts this workload with double checking. Each
fresh process runs `agx check --safe --jobs 1` on 25 copies of the
same input path, checking 104 definitions per copy. These are
medians from `/usr/bin/time -lp` over nine alternating pairs
after a warmup pair.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.11 | 0.08 | 22429696 | 1040141050 |
| Delayed lambda | 0.10 | 0.08 | 22102016 | 981416280 |

The wall-time difference is one timer tick. Peak RSS fell by
320 KiB and the instruction count fell by about 5.6% on this input.
