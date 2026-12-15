# HIR rendering with separate output helpers

Compare `00cd0fd82` with the split on arm64 macOS, Apple M5 Pro,
OxCaml 5.4.0+ox. Build `ag2o.exe` with one Dune job. Use
`/usr/bin/time -lp` to measure separate `ag2o dump hir sample.agda`
processes, including startup, checking, rendering and file output.
Warm each binary once, then interleave ten runs per binary.

The input begins with `module sample where` and
`open import Agda.Builtin.Nat using (Nat; _+_)`. For decimal N from 0
through 1023 append `field-N : Nat → Nat` and `field-N x = x + N`
on separate lines. Compare all 137,568 output bytes with the original
after every invocation, including the warmups.

| Median | Original | Split |
| --- | ---: | ---: |
| Wall seconds | 0.03 | 0.03 |
| User seconds | 0.02 | 0.02 |
| Peak resident bytes | 23,216,128 | 23,150,592 |
| Retired instructions | 205,210,975 | 205,608,054.5 |

Median peak resident memory fell by 64 KiB and median retired
instructions rose by 0.19%. The elapsed times have hundredth-second
resolution and the instruction ranges overlap. This short end-to-end
test cannot resolve small changes in rendering time.

[Raw samples](samples.csv) · [Decision](../../../decisions/1688_hir_output.md)
