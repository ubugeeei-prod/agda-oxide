# Preserve shared record arguments during refinement

The native inverse test covers all four evaluators. It checks
that an earlier projection can be recovered, a nested meta
can take the identical argument and neither a repeated variable
nor a later dependent field can be recovered. The source test
pairs an overloaded constructor with an undetermined family.
Agda 2.8.0 with double checking and the release at `6e63ced62`
with this change checked the 12 definitions of the companion
Agda examples. That release passed lint, 2,442 native cases
and 30 module-system HIR checks. A second targeted run after
relocating a local constructor test passed 850 cases.

In a 97-input comparison with Agda 2.8.0 double checking, all
four evaluators rejected the same 17 negative cases and accepted
79 of 80 positive cases. The remaining case requires reading a
field after the fixed field. It was also rejected on the baseline.
The implementation deliberately drops those projections because
their types can depend on the fixed field.

The [reference ABBA controls](controls.tsv) compare the release
at `55988e3ae` (base219n) with this change alone (gc229n).
A file with 256 refined local helpers checked 531 definitions.
Replacing the last result with a later dependent field failed
at the same location. Mean user time stayed at 0.03 s throughout.
Peak RSS on acceptance changed from 27,508,736 to 27,459,584
bytes and on rejection from 27,607,040 to 27,492,352 bytes.
Elapsed time on acceptance rose from 0.045 to 0.180 s under
concurrent load.
On `91a5b1950` with this change and the interleaved
copattern change, lint and 1,170 named cases passed. The
isolated release checked all 563 definitions of the pinned
Graded.Erasure.LogicalRelation.Value with all four evaluators.
