# Usage with a well-behaved zero

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,320](../2026_12_15_derived_grades/current.txt)
plus 1 newly verified path brings the total to **3,321 of 9,424** (35.24%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,268 for v0.9, 3,271 for 2d159b4d and 3,319 for f92da774.

Graded Type Theory reaches **221 of 472**. These modules were newly
verified on unmodified sources. Use the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted the corresponding imports. The four Ag2O modes
produced identical output and empty stderr in each batch below. Paths
omit the project prefix and .agda suffix. The check ran at b1e88daf.

## Outstanding resource cost

A separate single-root check of
Graded/Modality/Instances/Linear-or-affine/Examples/Bad/Nr.agda
using the same command in reference mode reached 18,382,749,696
bytes maximum RSS and 348.70 user seconds before manual termination
at 450.25 elapsed seconds. A sample during the run included index
unification and readback under the absurd clause check. This input
has no completed Ag2O verdict and is excluded from the total.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Graded/Usage/Properties/Has-well-behaved-zero | 1149 |
