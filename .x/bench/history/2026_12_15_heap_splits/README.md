# Heap reduction and usage

[Decision 1443](../../../decisions/1443_equality_splits.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,324](../2026_12_15_logrel_instance/current.txt)
plus 5 newly verified paths bring the total to **3,329 of 9,424** (35.32%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,276 for v0.9, 3,279 for 2d159b4d and 3,327 for f92da774.

Graded Type Theory reaches **227 of 472**. These modules were newly
verified on unmodified sources. Use the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted the corresponding imports. The four Ag2O modes
produced identical output and empty stderr in each batch below. Paths
omit the project prefix and .agda suffix. The final check ran at 8ac8bf28.
Agda checked all five through check_heap.agda, which also imported
Typed/Weakening and Normalization. An exploratory check of the former
reached 17,700,421,632 bytes maximum RSS before manual termination at
92.04 elapsed seconds. The latter stopped at 70:14 in the trial build.
Neither contributes to this count.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Graded/Heap/Untyped/Properties | 1321 |
| 1 | Graded/Heap/Reduction/Properties | 825 |
| 1 | Graded/Heap/Usage/Properties/Zero-one | 912 |
| 1 | Graded/Heap/Usage/Weakening | 755 |
| 1 | Graded/Heap/Reduction/Reasoning | 267 |
