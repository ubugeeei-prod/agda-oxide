# Copattern path checks

Compare `c7f1aa41` with [decision 0891](../../../decisions/0891_coinductive_path_projections.md)
on macOS arm64 with OxCaml 5.4.0+ox. Use the safe Cubical example
from the coinductive input projection test, replacing `coinductive`
with `no-eta-equality` and changing the tail type to `Nat`. Repeat the
prefix path declaration and its clauses under 64 distinct names.
Agda 2.8.0 accepts this input with double checking.

Each fresh process checks the same path 15 times with
`agx check --safe --jobs 1`. Both builds report 196 definitions per
input. Medians use nine alternating pairs after one warmup pair
measured with `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.06 | 0.04 | 21299200 | 606413147 |
| Projection checks | 0.06 | 0.04 | 21348352 | 606300469 |

Time was unchanged at this resolution and median peak RSS grew by
48 KiB. This measures the shared planning and boundary checks.
The coinductive case changes the result and is checked separately.
