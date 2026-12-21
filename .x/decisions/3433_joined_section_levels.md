# Infer a section level below a joined universe

In transport over a record in a joined universe, a section can leave
the equation `i ⊔ j ⊔ m Γ x = n Γ`. The join alone cannot determine the
level of the fixed operand. For instance, exchanging the two operands
of a lossy join also accepted examples left open by Agda 2.8.0.

Use the existing prefix comparison for the section and its parent.
Require a fresh final variable and two distinct rigid levels in the
outer context. Inspect at most 128 postponed constraints. Require
two unguarded equations at distinct origins where the same section
is applied to a record with eta and the outer variables agree exactly.
Both must demand the same member of the join. Check both endpoint
equations and the original join inside one trial before committing.
Leave the full queue for the usual retries.

The reduced transport from TypeTopology's ordinal exponentiation
proof checks when either level is chosen consistently. The mixed
case fails. The tests cover ordinary and lossy inference.

The full Supremum source progressed beyond its unsolved argument at
line 345. Conversion of a later ordinal product exhausted the default
step budget, so this change adds no path to the inventory.

See the [control measurements](../bench/history/2026_12_21_joined_section_levels/README.md).
