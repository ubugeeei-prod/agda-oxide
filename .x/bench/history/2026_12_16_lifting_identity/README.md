# TypeTopology lifting and a graded case expression

[Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,518](../2026_12_16_class_and_reflection_checks/README.md)
plus 7 newly verified paths bring the total to **3,525 of 9,424** (37.40%).

The [projected index change](../2026_12_16_projected_indices/README.md)
integrated as `7cbf2d5b` brings TypeTopology to 455/1,035. All
six originals under source at `db9692d2` passed Agda 2.8.0 with
`--no-default-libraries`. The same Ag2O executable as in the linked
experiment checked each root independently in reference, cached,
native and projection modes with one job, compact diagnostics,
source as the include directory and default limits.

| File under source | Definitions |
| --- | ---: |
| deprecated/StructureIdentityPrinciple.lagda | 178 |
| Lifting/IdentityViaSIP.lagda | 39 |
| Lifting/EmbeddingViaSIP.lagda | 26 |
| Lifting/Monad.lagda | 59 |
| Lifting/UnivalentWildCategory.lagda | 176 |
| Lifting/Miscelanea-PropExt-FunExt.lagda | 204 |

Slice.IdentityViaSIP and CoNaturals.Sharp exhausted the step budget.
Neither contributes to the total.

The [case expression checks](../2026_12_16_lambda_branches/README.md)
add Graded.Usage.Properties.Zero-one at `ba3a0777`. This brings
Graded Type Theory to 288/472. The earlier [agda-unimath checks](../2026_12_16_reflection_sections/README.md)
are already in the previous total.
