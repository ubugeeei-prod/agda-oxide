# 3021. Check discrete and compact interpretations and SupSum

Replay the original modules on the same release as the
[previous ordinal checks](3018_ordinal_interpretations.md).
The reference checker at 5313518ac still exhausts its budget on
Limit and CumulativeHierarchy-Addendum and fails to infer an implicit
argument at 848:13 of Hessenberg. A separate DomainTheory.Examples.Ordinals
run was stopped externally after 362 s during repeated conversion.
Keep those four paths pending.

Can the remaining ordinal termination failure be isolated from these
resource and inference failures? See the
[measurements](../bench/history/2026_12_21_ordinal_sup_sum/README.md).
