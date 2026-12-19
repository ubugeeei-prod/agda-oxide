# Record builders in projected indices

Release A used `cd9ad1cf8` and B used the same revision with the
[projected index change](../../../decisions/2658_projected_record_indices.md).
Both checked the pinned MLTT.Completeness.Nat with the mech_type_theories
and standard library source roots, one job, compact diagnostics and
reference evaluation. The [eight alternating checks](controls.tsv)
reported the same 440 definitions. Mean user CPU was 6.1425 and 6.1100
seconds. Peak resident sizes were 476,217,344 and 475,021,312 bytes.
Other checks ran concurrently. These small differences do not establish
a speedup.

With the same options Mint.Soundness.Nat failed at 255:25 in A.
B checked 587 definitions. Agda 2.8.0 accepted the same source and
the complete project entry point in a separate export.
