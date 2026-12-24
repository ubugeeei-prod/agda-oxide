# Keep the scan reserve for the arguments after an interrupted one

The termination checker scans solved arguments for recursive calls before it
quotes them. A clause has one scan of its own, one reserve for the arguments after
that scan is spent, and one larger dense scan.

Since [3558](3558_applied_argument_retry.md), an argument that spent the first scan
was tried again with the reserve. One large argument then spent both, and every
argument after it was quoted in full. In TypeTopology's `Iterative/Ordinals` that
exhausted the budget. `9cdcb532a` introduced the retry and is the first commit
that fails: 63b15d4fe accepts the module. The failure was first reported at 1:1,
and at 1139:21 once `b86180f51` made exhausted budgets report their position.

The interrupted argument now goes on to the dense scan, which did not exist when
3558 was written. The reserve stays for later arguments. A value that no scan can
finish is still quoted, so no possible call is dropped and the termination
criterion does not change.

`Ordinals/CumulativeHierarchy-Addendum`, the module 3558 was written for, still
passes. The new case in
[`termination_members_test.ml`](../../agda-oxide/semantics/elab/datatypes/termination_members_test.ml)
fails with the earlier code.

[Measurements](../bench/history/2026_12_24_reserve_for_later_arguments/README.md).
