# Inferring a shared index before a relation tactic

A proof of a binary relation can depend on the endpoint of the next
proof, just as a proof of equality can. For an applied datatype with at
least two arguments, let a direct macro wait for the eager operands.
Check the proof against its original domain after that step.

A reduced example joins a relation and an equality. The macro can read
both indices. The native checker and Agda 2.8.0 reject a changed index.
Numeric.Nat.BinarySearch now checks 32 definitions. The 102 macro
tests and the reflection differential pass.

See the [control measurements](../bench/history/2026_12_18_shared_relation_index/README.md).
