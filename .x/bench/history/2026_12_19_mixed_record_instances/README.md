# Mixed record parameters and instance goals

The [change](../../../decisions/2635_mixed_record_instances.md) restores
Mint.Soundness.LogRel at line 99. The [four release modes](integration.tsv)
agree on both previously recorded modules with one job, compact
diagnostics and the package and standard library source roots.

The [alternating controls](controls.tsv) on Container.Indexed produced
630 definitions each time. A used the coverage change on `3d6cacd6f`.
B included the typed pattern warning change and this fix on `db30f193e`.
Mean user time rose from 2.980 s to 3.045 s, with a 3.23 s B sample
during parallel checks. Peak RSS was 378,044,416 and 378,306,560 bytes.
The mixed build comparison does not isolate the cause of the increase.

A separate replay found an unresolved instance in CLayered.Presheaf
at line 890 in both builds and at `2d3b94cfc`. The cumulative package
counts do not represent a successful replay of that path here.
