# Local partial elements

[Decision 2205](../../../decisions/2205_local_partial_elements.md) ·
[Per-file samples](samples.tsv)

## Verification

Agda 2.8.0 with double checking and all four Ag2O modes agreed on
two local module applications and three invalid or unused variants.
Two inferred partial elements and two partial boundaries under a binder
now pass on both sides. All four wrong endpoints still fail.
The general filler regression also passes in all four modes. In the
combined build the declarations, instances, metas, expression and elab
suites passed 559 named cases plus four differential groups.

## Measurements

The [65 previously verified Mini paths](../2026_12_16_mini_groupoid/README.md)
were checked with one job, fresh processes and reference evaluation
on the same machine. A is 4b54548a. B adds the local telescope and
partial comparison changes in ad8ba136, 035acb23 and 3071366b, before
the independent instance replay, with the carrier test inlined.
Each run accepted the same 1,210 definitions across those roots.

| Run | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 5.63 | 5.17 | 61,505,536 | 53,541,717,233 |
| B | 5.75 | 5.25 | 61,259,776 | 53,518,982,797 |
| B | 5.74 | 5.28 | 61,259,776 | 53,515,444,902 |
| A | 5.58 | 5.12 | 61,407,232 | 53,536,262,225 |

Mean user time increased 2.33% and mean elapsed time increased 2.50%.
Instructions fell 0.04%. The host was shared during this run.
Keep the changes for their compatibility gains.
