# Solved constructor heads in Cubical Mini

Compare `36c05e44` plus the reversed interval family change
(`1c0279c9`) against the [unmarked constructor check](../../../decisions/2175_unmarked_solution_heads.md).
Build `agda-oxide/bin/ag2o.exe` with four Dune jobs on macOS arm64,
Apple M2 Max, OxCaml 5.4.0+ox.

## Original source

Use [Cubical Mini at fba95bc96223](https://github.com/cmcmA20/cubical-mini/tree/fba95bc9622375fa5920851f13e7492f1adaf36e)
and its `cubical-mini.agda-lib`. Run each check from the package
directory with `FILE` set to `src/Foundations/Base.agda`.

```
agda --no-default-libraries FILE +RTS -M3400M -RTS
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src FILE
```

Agda 2.8.0 accepted this file. Its additional `--double-check`
stopped in `Foundations/Prim/Extension.agda` at 20.27 with
`RelevanceMismatch`. The baseline Ag2O reference process reported
unsupported inline constructor translation at 503.32. The candidate
passed that point and reached the type comparison in `Jₚ-∙` at
522.25 in reference, cached, native and projection modes. This run
adds no module to coverage.

## Controls

The pragmas, records and head records executables passed 160 named
cases including differentials. On small sources Agda 2.8.0
`--no-libraries --ignore-interfaces --double-check` and all four
modes accepted closed and parameterized pair solutions. They
rejected total and partial failures to solve the two fields, an
incorrect pair, and an explicit marked non-eta constructor under
`--exact-split -Werror`. On a seventh case with the inferred pair's own
constructor marked inline, Agda accepted the clause while Ag2O
retained its unsupported diagnostic.

## Equivalent results

Use fresh reference processes and `/usr/bin/time -lp` in baseline,
candidate, candidate, baseline order on the following successful
modules. Output matched byte for byte per row.

| Input under src/Foundations | Wall seconds | User seconds | Peak RSS in bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| `Sigma/Base.agda` | 0.05 0.05 0.02 0.02 | 0.01 0.01 0.01 0.01 | 22085632 22003712 22020096 22102016 | 199456301 197513253 165000076 165055861 |
| `Notation.agda` | 0.10 0.11 0.11 0.11 | 0.10 0.10 0.10 0.10 | 29966336 29868032 29917184 29966336 | 948744278 945911416 945418977 945369795 |
| `Sigma/Base.agda` repeated | 0.02 0.02 0.03 0.03 | 0.01 0.02 0.02 0.02 | 22036480 22003712 22003712 22069248 | 166672399 165685172 165996973 165590490 |
| `Pi/Base.agda` | 0.03 0.07 0.04 0.05 | 0.03 0.04 0.03 0.03 | 23298048 23330816 23379968 23429120 | 257185106 258464205 256814949 257470200 |

Both binaries retired more instructions on the first two Sigma
processes. On the repeat, mean instructions fell by 0.17% on
Sigma and rose by 0.12% on Pi. Wall time on Pi rose and the
runs are too short for a reliable speed comparison.
