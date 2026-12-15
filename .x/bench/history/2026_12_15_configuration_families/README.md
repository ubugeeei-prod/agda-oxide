# Modality configurations and quantity translation

[Decision 1452](../../../decisions/1452_configuration_families.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,340](../2026_12_15_paired_projections/current.txt)
plus 6 newly verified paths bring the total to **3,346 of 9,424** (35.51%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,293 for v0.9, 3,296 for 2d159b4d and 3,344 for f92da774.

Graded Type Theory reaches **233 of 472**. These modules were newly
verified on unmodified sources. Use the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted the corresponding imports. The four Ag2O modes
produced identical output and empty stderr in each batch below. Paths
omit the project prefix and .agda suffix. Ag2O used the isolated build b5c643b4 with all three changes.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Graded/Modality/Morphism/Configuration | 2288 |
| 1 | Graded/Modality/Extended | 2246 |
| 1 | Graded/Modality/Morphism/Backward-instances | 290 |
| 1 | Graded/Modality/Morphism/Forward-instances | 263 |
| 2 | Graded/Mode/Instances/Zero-one/QuantityTranslation | 1573 |
| 2 | Graded/Mode/Instances/Zero-one/QuantityTranslation/Identity | 245 |

## Controls

Agda 2.8.0 and the four evaluators agreed on 11 reduced controls
across the three changes. With the final change the native unification,
datatype, instance and generalization tests and differential checks
passed 459 cases. The comparison uses the first command in the linked
procedure with reference evaluation and the single source
Graded/Modality/Morphism/Type-configuration.agda. All timed runs
produced identical output for 1,155 definitions on the pinned compiler.

Each row shows before, after, after, before with /usr/bin/time -lp.
The first comparison is a0c97451 to 94d9db5c (integrated as 8bae0d81).
The second is 94d9db5c to b5c643b4 (integrated as 4ac55020).
Mean user time rose 2.8% and fell 1.1% respectively under concurrent
load. Both mean instruction changes are below 0.1%.

| Change | User s | Peak RSS bytes | Retired instructions |
| --- | --- | --- | --- |
| Bound projections | 8.52 8.55 8.45 8.02 | 772259840 772341760 771309568 772521984 | 59185654378 59169762712 59186803987 59195961213 |
| Family arguments | 8.45 8.32 8.20 8.25 | 771604480 773767168 772702208 774553600 | 59236781183 59222602696 59264559062 59263117786 |
