# Solve the surrounding size before using a copattern bound

Equality's Conat chains proofs of bisimilarity. Its copattern introduces
a size j below the current step's size. Checking the inner comparison
before the enclosing chain supplied its result left the upper bound of
j unknown. The graph then had no hypothesis to justify the recursive call.

If a record parameter is a metavariable in a pending size comparison,
check the copattern clauses now and finish their metavariables with
the enclosing declaration. Solve clusters by their oldest metavariable.
Merging a later constraint can otherwise move the cluster that determines
the bound after the one that needs it. Keep the final comparisons in
their original contexts. This ordering does not resolve cyclic dependencies.

The reduced chain checks in Agda 2.8.0 and the release checker. Replacing
its result size by infinity while the input size is arbitrary fails in
both. All 36 size cases and the differential passed. Conat advances
from line 638 to line 833 where a nested successor of infinity remains.

See the [standard library controls](../bench/history/2026_12_19_copattern_size_bounds/README.md).
