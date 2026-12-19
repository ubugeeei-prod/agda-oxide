# Share completed visits in finite ordinal clauses

Checking Cubical Mini's `Structures.FinOrd` exhausted the ordinary
checking budget. A sample showed instance search reading the same
application subtrees repeatedly while collecting dependencies of
postponed equations. After removing those repeated walks, another
sample showed clause member discovery walking shared syntax.

Collect the set of blockers directly during readback. The predicate
always returns false so both sides and all siblings contribute, and the
private readback table dies with each walk. Order is immaterial because
a trial only asks whether it assigned a member of this set. Keep quotation
when rewriting or capturing operands can observe the order of forcing.
Check the set before assignment, after assignment and after rollback.

In the [bounded clause table](2335_clause_visits.md), let a completed
physical match start a new window of 32 probes. A window of misses
restores sparse sampling. Preserve the initial delay, table capacity,
per-probe charges and normal visits on misses. A later group member
after forty shared trees must still be found. The distinct-tree test
continues to exercise both completion and exhaustion.

The [package measurements](../bench/history/2026_12_19_cubical_mini_finite_ordinals/README.md)
include both the failed intermediate run and a successful control.
The sibling finite set proof still stops in a reflected field goal.
