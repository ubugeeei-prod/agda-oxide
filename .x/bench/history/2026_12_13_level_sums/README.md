# Level sums, instance arguments and syntax binders

The [elaboration changes](../../../decisions/1070_level_sums_and_binders.md)
let agx check these unmodified modules with their imports. Agda 2.8.0
also accepted all three with --double-check using the [same options
as for cones](../2026_12_13_cones/README.md).

| File under the project source root | Definitions |
| --- | ---: |
| agda-unimath foundation-core/universal-property-truncation.lagda.md | 17 |
| agda-unimath foundation/strictly-involutive-identity-types.lagda.md | 90 |
| TypeTopology UF/Logic.lagda | 139 |

In separate reduced checks, the two checkers agreed on acceptance
or rejection in 13 universe, 15 instance and 19 notation examples.
The native tests include finite and infinite sorts, an indexed
instance with a wrong result and use before a signature.

Repeat the [alternating reference check](../2026_12_13_cones/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.S2.Base with one job.
All [eight pairs](pairs.csv) after warmup gave identical success lines.
Other corpus jobs were active during this run.

| Apple Silicon macOS, medians | Wall (s) | User (s) | Peak RSS (bytes) | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| 0dd0a58e | 1.190 | 1.095 | 130,883,584 | 7,619,483,770 |
| Combined changes | 1.205 | 1.105 | 130,965,504 | 7,621,188,878 |

The wall median rose by 15 ms. The instruction count increased by
0.02%. Retain the changes for the additional source coverage.
