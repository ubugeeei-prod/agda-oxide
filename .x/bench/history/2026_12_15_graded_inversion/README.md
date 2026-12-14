# Graded configurations and usage inversion

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,308](../2026_12_15_instance_fields/current.txt)
plus 8 newly verified paths bring the total to **3,316 of 9,424** (35.19%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,263 for v0.9, 3,266 for 2d159b4d and 3,314 for f92da774.

Graded Type Theory reaches **216 of 472**. These modules were newly
verified on unmodified sources. Use the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted the corresponding imports. The four Ag2O modes
produced identical output and empty stderr in each batch below. Paths
omit the project prefix and .agda suffix. Batches 1 and 2 ran at
47e5c1f4, batch 3 at b1e88daf. [Decision 1435](../../../decisions/1435_matchable_binders.md)
explains why Inversion now checks without assuming record eta.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Configuration-types/Configuration | 1765 |
| 1 | Definition/Untyped/Bool/Erased | 1458 |
| 1 | Definition/Untyped/Sum | 810 |
| 1 | Graded/Derived/Omega/Zero-one | 316 |
| 1 | Graded/Heap/Assumptions | 560 |
| 2 | Graded/Modality/Morphism/Type-configuration/Examples | 2528 |
| 3 | Configuration-types/Configuration/Zero-one | 1457 |
| 3 | Graded/Usage/Inversion | 1208 |
