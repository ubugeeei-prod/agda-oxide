# Decidable assumptions and erasure

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,305](../2026_12_15_graded_usage/current.txt)
plus 3 newly verified paths bring the total to **3,308 of 9,424** (35.10%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,255 for v0.9, 3,258 for 2d159b4d and 3,306 for f92da774.

Graded Type Theory reaches **208 of 472**. These modules were newly
verified on unmodified sources. Use the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted the corresponding imports. The four Ag2O modes
produced identical output and empty stderr in each batch below. Paths
omit the project prefix and .agda suffix. All ran at 47e5c1f4. See
[decision 1434](../../../decisions/1434_record_instances.md) for the role of
instance visibility.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Graded/Usage/Decidable/Assumptions | 879 |
| 1 | Graded/Modality/Instances/Affine/Examples/Bad/No-nr | 883 |
| 1 | Graded/Modality/Instances/Erasure/Combined/Properties | 543 |
