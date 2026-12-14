# Reduction, syntactic reasoning and admissible rules

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,263](../2026_12_15_typed_substitution/current.txt)
plus 11 newly verified paths bring the total to **3,274 of 9,424** (34.74%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,221 for v0.9, 3,224 for 2d159b4d and 3,272 for f92da774.

Graded Type Theory reaches **178 of 472**. These are new verification
results. Reduction already passed in a separate run at fb832f99.
We have not established that each module previously failed.

Use [the original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted all eleven imports. At 8c228823 the four Ag2O
evaluators gave identical stdout and empty stderr in each of two batches.
The paths below omit the common Definition/Typed prefix and .agda suffix.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Properties/Reduction | 980 |
| 1 | Properties/Admissible/Level | 902 |
| 1 | Reasoning/Reduction | 208 |
| 1 | Reasoning/Term | 224 |
| 1 | Reasoning/Type | 195 |
| 1 | Syntactic | 170 |
| 2 | Decidable/Internal/Universe-level | 318 |
| 2 | Properties/Admissible/Lift | 869 |
| 2 | Properties/Admissible/Unit | 1023 |
| 2 | Properties/Admissible/Empty | 644 |
| 2 | Properties/Admissible/Pi-Sigma | 989 |
