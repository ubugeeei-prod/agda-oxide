# 2698. Number hypotheses after their dependencies

Splitting on equality can replace a variable by an expression using
a later binder. The reflected context then needs a new order. Choose
the earliest remaining variable whose type depends only on earlier
entries. Visiting dependencies recursively failed the Agda 2.8.0
control with an unrelated variable between a proof and its dependency.

Build the order for a bare macro in a refined telescope of at most
256 slots. Charge the graph traversal to the step budget. Keep the
original behavior for larger scopes and cycles, including withholding
domains that would escape. Explicit arguments already have a numbering
when the macro starts. Remapping them here broke Numeric.Nat.Properties.

Use the same permutation for reflected goals, normalized domains and
the solution read back by the elaborator. Read each domain in the full
environment but number variables in its own prefix. Refuse extension
of a reordered context by getContext and leave generated clause
variables unsupported there.

After the split, Agda 2.8.0 and the checker both expose q, z, p, m, k
in that order. Variable 3 is a natural and variable 2 is an equality.
The [measurement](../bench/history/2026_12_19_reordered_reflection/README.md)
also records the next obstruction in Numeric.Rational.
