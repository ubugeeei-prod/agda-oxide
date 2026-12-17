# Compare type constructors inside a repeated argument

A Calf continuation can use meta⁺ with different source types on the
two sides of a diagonal pattern. The matcher compared the heads but
could not distinguish the types inside them. It then stopped before
trying the next rule.

Two different defined datatype heads cannot be convertible, including
when one denotes a record with eta. This test concerns the types
themselves. Keep comparison of record inhabitants unchanged. The
enclosing spine still requires a rigid head to propagate the mismatch.

Agda 2.8.0 with --double-check and the native test use the fallback
for tags carrying Nat and an empty record, and the diagonal rule for
two copies of the Nat tag. See the [control runs](../bench/history/2026_12_18_type_tags/README.md).
