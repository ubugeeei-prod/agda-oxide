# Inherited indices after pattern matching

[Decision 1417](../../../decisions/1417_inherited_indices.md) · [New files](additions.txt) · [Cumulative list](current.txt)

## Additional projects

Graded Type Theory passes **155 of 472** modules. The [previous 3,244](../2026_12_15_context_pairs/current.txt)
plus seven files give **3,251 of 9,424** (34.50%), including 87
[explicit-root checks](../2026_12_15_explicit_roots/README.md). These
additions are independent of Cubical. Totals with a single Cubical
revision are 3,198 with v0.9, 3,201 with 2d159b4d and 3,249 with f92da774.

## Replay

Individual checks at e8d689cb all failed at 288:5 in
`Definition/Typed/Properties/Admissible/Level/Primitive.agda`.
Agda 2.8.0 checked a module importing the seven original files.
With the change, each of the [four evaluators](../2026_12_15_qualified_sections/README.md#replay)
checked 3,874 definitions, with identical stdout and empty stderr.
Pass the first five paths and last two paths separately, in list order,
with the same pinned library roots and a single job. A size constraint
in Substitution.Primitive.Primitive at 2077:8 remains open.

## Common work

Run `Definition/Typed/Properties/Well-formed.agda` alone with the
reference evaluator and the same exported roots on Apple silicon
with pinned OxCaml. Use `/usr/bin/time -lp` in before, after, after,
before order. The 290-definition output matched byte for byte.

| Version | User seconds | Instructions (billions) | Peak RSS (bytes) |
| --- | --- | --- | --- |
| e8d689cb | 5.89, 6.39 | 47.993, 48.074 | 677871616, 678264832 |
| With inherited indices | 6.14, 5.92 | 48.075, 48.136 | 680001536, 679804928 |

Average instruction count rose 0.15% and maximum RSS rose 0.26%.
The timing ranges overlap under concurrent load.
