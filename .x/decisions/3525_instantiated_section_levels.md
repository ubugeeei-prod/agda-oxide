# Check a section level at its record instance

A level in a section may still be open after solving its outer
universe. In TypeTopology's Taboos, the remaining join compares
`m Γ x ⊔ i` with `m Γ record ⊔ i`. An independent equality at a
different origin determines the exact level at that record.

In lossy inference, inspect at most 128 pending equations for a solved
alias of that endpoint. Require the same ordered variables, the same
eta record by conversion, a fresh final variable and a rigid level
from the common context. A bound alone is insufficient. Try the
constant solution only for a fresh, unfrozen section at its own
origin. Recheck both original equations inside the trial, keeping the
queue intact for normal retries.

The tests cover guarded and missing evidence, different records,
scope, the search limit and ordinary inference. The checker gets past
the open argument at 593:22. Comparing another ordinal product later
in the module still exhausts the step budget.

See the [control measurements](../bench/history/2026_12_22_instantiated_section_levels/README.md).
