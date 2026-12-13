# Truncated types and dependent lists

The [path coverage and elaboration changes](../../../decisions/1067_truncated_types.md)
bring the [cumulative list](checked.txt) for Cubical f92da774 to
526 of 1,257 modules. The [previous run](../2026_12_13_dependent_fibers/README.md)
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
