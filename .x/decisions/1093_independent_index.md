# Retry a split after solving an independent final index

An equation on a computed index such as `finj x` can be blocked until
a later equation fixes `x`. Retry only for a stuck comparison with one
final comparable index and an independent domain. Preserve the original
split boundary and use typed index comparison on both equations.
Exclude sized types, index fields and cases needing generalization.

A small stuck computation, a dependent example and three negative
controls agreed with Agda 2.8.0 in all four modes. The 67 index cases
passed. Graph.Examples checked 79 definitions. See the
[control](../bench/history/2026_12_13_lattices/README.md).
