# Substitution and erasure in Graded Type Theory

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,261](../2026_12_15_sealed_matches/current.txt)
plus 2 newly verified paths bring the total to **3,263 of 9,424** (34.62%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,210 for v0.9, 3,213 for 2d159b4d and 3,261 for f92da774.

Graded Type Theory reaches 167 of 472 modules.

## Replay

Run the [reference command and three other modes](../2026_12_15_qualified_sections/README.md#replay)
on both paths together in list order at 8c228823. All modes printed
identical output with 1,110 definitions in Substitution and 834 in
Erased.Primitive. No diagnostics were emitted.

Substitution requires the [record parameter](../../../decisions/1425_record_parameter_fields.md)
and [captured index](../../../decisions/1426_captured_indices.md) fixes.
Erased.Primitive already passed individually at fb832f99.
Agda 2.8.0 accepted both original modules with the
[pinned libraries](../2026_12_15_substitution_conversion/README.md#original-sources).
