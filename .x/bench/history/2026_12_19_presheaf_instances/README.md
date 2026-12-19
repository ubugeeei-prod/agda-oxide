# Recover the layered presheaves

At `86ff1d4a7` the reference checker rejected CLayered.Presheaf at 890
and Layered.Presheaf at 565, plus the two README imports. Agda 2.8.0
accepted all four original files in an export with the pinned standard
library. With [method comparison](../../../decisions/2642_presheaf_instances.md)
all [four release modes](integration.tsv) agree on 256 and 149 definitions
and zero for the import modules. The cumulative count stays unchanged.

The [alternating controls](controls.tsv) checked Equality's Container.Indexed
with the package and standard library roots, one job and compact diagnostics
in reference mode. A was `86ff1d4a7` and B added the comparison. All eight
fresh processes reported 630 definitions. Mean user CPU was 2.9750 and
2.9725 seconds. Maximum RSS was 378,503,168 and 378,044,416 bytes.

Before this fix, the separate replay at `d7cda188f` matched the
[earlier counts](../2026_12_19_graded_examples/replay_bda975155.tsv)
byte for byte for all 1,571 files in the 14 complete projects across
four modes. This replay did not include the layered presheaves.
