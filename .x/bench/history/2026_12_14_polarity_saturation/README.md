# Saturating argument-use masks

Compare `01b64aca` and the [1259](../../../decisions/1259_polarity_saturation.md)
candidate with the same pinned OxCaml compiler and the default limits.
The unification source was compiled with `-O3` in both builds.

## Equal-output control

Run three alternating fresh-process pairs at low scheduling priority
using `/usr/bin/time -lp` and the following arguments.

```
ag2o check --jobs 1 --diagnostics compact --include .x/fixtures/git/logrel_mltt --include .x/fixtures/git/standard_library/src .x/fixtures/git/logrel_mltt/Definition/LogicalRelation/Substitution/Introductions/Fst.agda
```

All six runs checked 76 definitions, with byte-identical output and
no diagnostics. [Raw pairs](pairs.csv) include a peak RSS increase
of 1,179,648 bytes at the median.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 2.74 | 2.67 |
| User seconds | 2.63 | 2.58 |
| Peak RSS bytes | 312,393,728 | 313,573,376 |
| Retired instructions | 22,245,441,688 | 21,790,896,262 |

In a separate check, substitute `Definition/LogicalRelation/Fundamental.agda`
under the same fixture root. The baseline exhausted the default budget.
The candidate checked 366 definitions in 23.41 seconds at 611,549,184
bytes peak RSS. The different outcomes exclude this run from the timing
comparison.

## Semantic controls

The native suite passed 238 named cases. Two scratch mutations were
detected. Always visiting siblings exhausted the one-step control.
Always stopping after the first body broke a stuck-call argument
comparison. Agda 2.8.0 with `--double-check --no-libraries` accepted
the adjacent specification, and the candidate checked 1,070 definitions.

As an independent oracle, use a function on two natural numbers.
Its zero clause returns zero and its successor clause returns the
predecessor. Try replacing each result independently with the second
argument. For a variable `n`, Agda 2.8.0 and both builds accepted
`refl : f n 0 ≡ f n 1` only when neither result was replaced.

## Project replay

The prior 64 logrel-mltt paths retained byte-identical output. Run each
of the [21 additions](additions.txt) with the same include roots and
default budgets as the control above. This brings the lower bound to
**85 of 94**. Eight other roots encounter the same error in
`Definition/Conversion/Symmetry.agda` at 42:52. We stopped
`FullReduction.agda` due to memory growth and excluded it from the count.
