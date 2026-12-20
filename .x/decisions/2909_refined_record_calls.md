# Follow a refined record through a second with-clause

In Graded Type Theory a pattern lambda passes an entire quotient record
to a lemma. One split already equated its indices to projections of the
other record. Comparing the rebuilt argument as a whole loses the
connection between a recursive field and the caller's original pattern.

For callers with recorded captures, follow one immediate inductive record
split on such an argument to the callee's own with-function. Require one
branch without extra index refinements and a helper in the same component.
Pass bare field variables in constructor order. Opaque arguments supply no
descent. Reject this shortcut when a local definition or helper input
mentions the recursive component. Traverse all original arguments too.

Agda 2.8 with double checking and the new release agree on the tree
traversal with swapped arguments. Both reject rebuilding the parents
and a nondecreasing call inside a trailing argument. All 17 termination
shape cases, the differential checks and focused suites passed.
The reference checker completed 2,019 definitions in the pinned
irrelevance module. Verify the merged build separately for coverage.

See the [control measurements](../bench/history/2026_12_21_refined_record_calls/README.md).
