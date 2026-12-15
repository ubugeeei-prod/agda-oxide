# Internal decidability tests

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,321](../2026_12_15_zero_usage/current.txt)
plus 1 newly verified path brings the total to **3,322 of 9,424** (35.25%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,269 for v0.9, 3,272 for 2d159b4d and 3,320 for f92da774.

Graded Type Theory reaches **222 of 472**. These modules were newly
verified on unmodified sources. Use the [original-source procedure](../2026_12_15_substitution_conversion/README.md#original-sources).
Agda 2.8.0 accepted the corresponding imports. The four Ag2O modes
produced identical output and empty stderr in each batch below. Paths
omit the project prefix and .agda suffix. The final check ran at a0bbfcf7.
[Constructor parameter recovery](../../../decisions/1438_constructor_result_scope.md)
and [operand order](../../../decisions/1440_wrapped_input.md) combine to clear
three successive failures at 126:3, 344:3 and 688:9.

| Batch | Module | Definitions |
| --- | --- | ---: |
| 1 | Definition/Typed/Decidable/Internal/Tests | 735 |
