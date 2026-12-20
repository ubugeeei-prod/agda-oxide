# Link the result levels of inherited function families

Equality's Sigma-cong stopped at 478:7 after the [quotation repair](../../../decisions/3074_reduced_field_quotations.md).
The two displayed endpoints looked identical, but their implicit
elimination levels were different. Ordinary Agda 2.8.0 checked
Sigma-cong as an import of M.Function. The reduced dependent split
and its reflexivity proof also passed double checking, and leaving
the proof open failed in both implementations.

The [release with this change](integration.tsv) and the [combined
release](combined.tsv) with the copied index guard each checked the
original file in all four modes with one job and default limits.
Both reported 768 definitions. The [previous record](../2026_12_19_equality_sigma_cong/README.md)
reported 774 on the same source digest. This restores an already
counted file and contributes no additional credit. The downstream
failures moved to M.Function 689:13 and Variant.Coalgebra 318:28.

Lint and 1,533 named tests passed with this change and 1,570 with
the guard. The [eight runs](controls.tsv) compare 1f7a47715 with this
change on Equality's Function-universe. Both checked 1,495 definitions
in compact reference mode. Mean user CPU rose from 2.9925 to 2.9950 s
and maximum RSS rose from 278,052,864 to 278,413,312 bytes with other
work running concurrently.
