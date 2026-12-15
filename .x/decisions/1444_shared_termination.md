# Preserve checked let calls in large termination checks

A postponed constructor can contain a lifted let that occurs many
times. Expanding every occurrence while assigning the placeholder
can produce a much larger tree than the source. Try an assignment
that preserves checked calls when there are no argument inference
marks, rewriting, active path dimension or operand capture. Limit
the search for the let to 64 applications. Use ordinary comparison
if the trial fails. Restore the call mode on exit.

Even a compact readback can repeat the same application down many
branches. Track completed visits after 65,536 applications in one
walk, with 512 buckets of 16 slots and physical identity checks.
A hash collision or eviction can only cause another visit. Keep
separate walks for mutual membership and unresolved metavariables.
A failed meta-free test stops the traversal. During call collection,
reuse visits only in a single large expansion, with the same
environment by identity and separate tables for guarded and
unguarded positions. Do not enable that shortcut with active paths
or rewriting.

[Full reduction and the stable control](../bench/history/2026_12_15_full_reduction/README.md)
motivate the threshold. A 2,048-application trial added 9.94% retired
instructions in the control. The larger threshold avoids paying for
the tables on ordinary terms. The remaining question is whether
Canonicity is spending its step budget on distinct conversions.
