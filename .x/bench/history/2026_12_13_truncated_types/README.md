# Truncated types and dependent lists

The [path coverage and elaboration changes](../../../decisions/1067_truncated_types.md)
bring the [cumulative list](checked.txt) for Cubical f92da774 to
527 of 1,257 modules including the additional import below.
The [previous run](../2026_12_13_dependent_fibers/README.md)
covered 524. Run agx check with the repository as the include root,
two jobs and compact diagnostics on Cubical/Data/List/{Dependent,FinData}.agda
in that order. Reference, native, cached and projection modes gave identical
output (25 and 12 definitions) and empty stderr. Agda 2.8.0 accepted both
imports using the [same procedure](../2026_12_13_reflected_set/README.md)
with module Checked364Fin and SHA-256
`5a2f29fa5388de7bfaf1464d07c4963f46e5d1782d10e26ab3f4b102db3e38c3`.

## Equal-output control

Repeat the [alternating control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
with one reference worker on HITs.FiniteMultiset.Properties and HITs.S2.Base.
All [eight measured pairs](pairs.csv) after warmup produced identical
success lines (52 and 4 definitions).

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| f93e1e72 | 0.900 | 0.860 | 131,989,504 | 7,585,923,221.5 |
| Combined changes | 0.900 | 0.870 | 131,309,568 | 7,594,137,716 |

Elapsed time held steady. User time rose 0.01 s and instructions rose
0.11%. Peak RSS fell 0.52%. Retain the changes for compatibility.

## Argument problems and shared delimiters

The [follow-up](../../../decisions/1068_argument_problems.md) adds
Cubical.Homotopy.MayerVietorisCofiber to the confirmed list (16 definitions).
Agda 2.8.0 checked it as Checked366Mv, SHA-256
`1349880b79530185dbde0020226bb5da8b2c3dc84150543053ec90479346a2b5`.
Run the two list modules above followed by the cofiber module with
one job. All four evaluators agreed and emitted no diagnostics.

Repeat the [same control](#equal-output-control) with b01afcd2.
All [eight pairs](argument_pairs.csv) had identical success lines.
Median elapsed time rose from 0.905 to 0.925 s and user time from
0.87 to 0.88 s. Peak RSS fell from 131,317,760 to 131,088,384 bytes.
Retired instructions rose 0.20% from 7,608,188,338.5 to 7,623,186,891.
Accept this cost for the depth checks and parsing fix.
