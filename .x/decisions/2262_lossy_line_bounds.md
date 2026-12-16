# 2262. Scope lossy transport bounds to the current solutions

A lossy comparison can assign metas before opening a family. At that
point its enclosing table has an older solution count. The previous
line reader respected the disabled table even when opening and closing
the line repeatedly traversed the same large subtree in GroupPath.

Reuse a live table. If there is none for the current solutions, borrow
a fresh lazy table for the dynamic extent of the lossy line. Keep
[the line reader](1387_line_bounds.md) for unique calls and preserve the
existing exclusions for marked calls, rewriting and operand capture.
The [queue limit](2160_bound_queues.md) stays at 256 entries per table.
A new solve disables these entries. Restore the enclosing table on
success and exceptions so a sibling trial with a different solution
at the same count cannot observe them.

The [tests](../../agda-oxide/semantics/core/unify/unify_capture_bounds_test.ml)
exercise sharing inside a line and two trials with different assignments,
including rollback after a mismatch. The unchanged [model](../../agda-oxide/semantics/core/eval/eval_limits.agda)
checks the bound for live variables in Agda 2.8.0 and four evaluator
modes. Table lifetime is tested in the implementation.

[Full and prefix measurements](../bench/history/2026_12_16_lossy_line_bounds/README.md)
show lower work on both. Accept the higher peak RSS on the full diagnostic
for now. Can the remaining repeated reductions be shared without holding
their environments across trials?
