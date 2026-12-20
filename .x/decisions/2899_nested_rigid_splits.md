# 2899. Follow rigid splits in Calf continuations

The [rigid continuation check](2629_rigid_continuations.md) could
distinguish a case split on an operation of locals. A continuation in
Calf instead splits on a product whose left operand folds a list.
The right unit rule stayed undecided, so the left unit rule never ran.

Follow the first split of a defined function through plain binders.
The scrutinized slot is counted from the start of the full argument
list, including any later arguments. Require a rigid blocker, no
rewrite rules on these heads, an ordinary non-eta split, application
arguments only, and a bare local at the end. Limit the new walk to
four calls of at most 16 arguments. Reject the head match only when
the split cannot expose the return postulate.

The regression has a fold splitting its second input before binding
its third. Agda 2.8.0 and the checker accept the computed branch and
reject replacing it with a fixed return. Can a similarly bounded
check handle a split after a local definition? See the
[measurements](../bench/history/2026_12_20_nested_rigid_splits/README.md).
