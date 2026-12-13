# Project the image of a higher inductive composition

Infer the implicit universe and carrier of a saturated homogeneous
composition from the expected datatype when its sort is known. This
gives Glue sides their type before leaving the face context. Keep the
checks on the sides, their agreement with the base and both endpoints.

A split on a higher inductive type can be stuck because its result is
a pair. For a rigid single argument, map an independent projection
over the image of the sides and the base. Require a defined eta record,
the correct field identifier and a closed datatype as the field type.
A dependent second field still needs a filler. Fall back to ordinary
copattern projection when the rule does not apply.

Two positive examples and six negative controls in the elaborator
suite agree with Agda 2.8.0 in all four modes. Torus.Base now checks
both winding number equations and stops at the positivity check for
the square at line 104. KleinBottle.Properties reaches the transport
at line 199. Neither file counts toward coverage.

## Matched work

Use the higher inductive split test through the definition of
`still`. Append 250 copies with fresh names of reflexivity for each
projection of `pair (walk i)` and a composition with the two sides
`(b , b)` and `(loop j , b)` over the base `(b , b)`.
Both ffc1db5c and the change check 757 definitions. Run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact stress.agda`
in reference mode on Apple Silicon. Warm up once and alternate order
for [eight pairs](../bench/history/2026_12_13_free_groups/compositions.csv).

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| ffc1db5c | 0.05 | 0.05 | 25,935,872 | 529,848,571 |
| Projected compositions | 0.05 | 0.04 | 25,124,864 | 500,922,526 |

The wall medians coincide at the timer's resolution.
