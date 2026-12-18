# Recover the index of a function-valued clause

An explicit argument can require an otherwise blocked type family
to expose a function. Probe ordinary clause inversion against a fresh
function type. Roll back the entire probe, including any older unknown
temporarily assigned to its domain. Only replay a fieldless constructor
of an unindexed datatype for the direct blocking argument. Require the
actual family to reduce to a function without new constraints, then
check the written argument against that telescope. Keep cubical terms,
operand capture and rewriting on their existing paths.

Agda 2.8.0 with double checking agrees on the reduced example, including
a carrier determined by the last argument. Both checkers reject two
possible function branches, an explicit nonfunction and a wrong input.
The new tests also check the selected constructor by reflexivity.

The Equality reference check moves from line 3763 to an unsolved
function at line 4471. No module is added yet. The concurrent control
averaged 20.3% more user CPU. A repeat after the tests finished did
not reproduce the slowdown.

See the [control measurements](../bench/history/2026_12_19_blocked_function_index/README.md).
