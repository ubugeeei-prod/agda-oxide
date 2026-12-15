# Equivalence relation for conversion

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,323](../2026_12_15_logrel_symmetry/current.txt)
plus 1 newly verified path brings the total to **3,324 of 9,424** (35.27%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,271 for v0.9, 3,274 for 2d159b4d and 3,322 for f92da774.

The integrated [mutual split fix](../../../decisions/1442_logrel_symmetry.md)
at a5b7685d also checks Definition/Conversion/EqRelInstance.agda,
bringing LogRel-MLTT to **87 of 94**. Use the [same oracle and
command](../2026_12_15_logrel_symmetry/README.md) with that root
alone. The reference process shared a busy host. All four modes
exited successfully with identical stdout for 137 definitions and
no checker diagnostics.

| Mode | Elapsed s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 162.70 | 71.37 | 4857659392 |
| cached | 78.12 | 73.90 | 4873273344 |
| native | 78.36 | 73.91 | 4859723776 |
| projection | 77.94 | 73.97 | 4849844224 |

The original combined check with Symmetry exhausted the step
budget. In separate reference invocations Conversion/Decidable.agda
still exhausted its budget and we stopped
Conversion/Consequences/Completeness.agda at 136.60 elapsed seconds
and 16,123,281,408 bytes peak RSS. Neither is counted.
