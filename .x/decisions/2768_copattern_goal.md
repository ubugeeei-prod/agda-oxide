# 2768. Preserve written family names in copattern goals

In Cubical Mini Structures.FinSet, the tactic on `axioms-prop`
asks for its type with reduction restricted. The auxiliary function's
read-back signature had already unfolded `is-prop` to a path type.
The checked constructor telescope still contains the family name.

For a direct clause with the original context slots, look up the
current auxiliary among the active record's fields. Require the
parent signature to end in that record applied to its full parameter
list. Instantiate the written domain with these parameters and earlier
projections of the applied parent. Keep the existing conversion test
against the inferred type and fall back to the auxiliary signature
if the source is unavailable or cannot be reflected. Ordinary type
checking and normalisation still use the original auxiliary.

A macro checks the family, an outer variable underneath a binder and
the projection of an earlier field. Agda 2.8.0 and the release checker
both reject the inner variable in place of the outer one. See the
[control](../bench/history/2026_12_19_copattern_goal/README.md).
