# Equality goals for proof macros

Compare 0aac66e7c (A) with the [macro planning change](../../../decisions/2409_equality_macros.md)
(B). Run the [ByEq control](../2026_12_15_reflected_clauses/README.md)
with one job in reference mode. The release processes reported identical
output for 23 definitions.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 3.25 | 3.17 | 337903616 | 38942322639 |
| B | 3.21 | 3.15 | 337969152 | 38929712011 |
| B | 3.29 | 3.22 | 338132992 | 38931821691 |
| A | 3.34 | 3.27 | 338198528 | 38934585170 |

User time averaged 3.22 s on A and 3.185 s on B. Peak RSS on B
fell within the range of A. Retired instructions varied by less than
0.04% across the four samples.
