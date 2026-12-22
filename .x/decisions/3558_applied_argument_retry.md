# Retry an interrupted argument scan with the shared reserve

A clause scan could run out in the middle of a solved argument.
If it ran out before the argument, the checker used the shared
reserve from [3281](3281_applied_clause_scan.md). If it ran out
during the same argument, the checker immediately materialized the
entire proof. This occurred while inspecting a membership proof in
Ordinals.CumulativeHierarchy-Addendum.

In retained mode retry the whole applied value from the existing
clause reserve when the first traversal runs out. Each group member
is collected once. Keep the complete quotation fallback when the
retry is inconclusive, including a spent reserve or a flexible head.
The two allowances remain shared across the clause. Neither the step
budget nor the termination criterion changes.

An unused captured group member forces inspection of a solved
application. With a wide function type containing identity calls,
the earlier checker exhausted 2,048 steps. The new checker finds
no group member in the selected closure and still finds a genuine
member after the wide argument. All 103 focused cases passed.

The pinned addendum now checks 653 definitions in each of the
four evaluation modes within the default budget. How often do
other retained proofs reach the full quotation fallback?

See the [control measurements](../bench/history/2026_12_22_applied_argument_retry/README.md).
