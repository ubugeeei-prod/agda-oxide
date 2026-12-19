# 2702. Inspect closed instance goals in speculative reflection

Cubical Mini's projection tactic reduces a projection, checks an
unknown at a specific type and queries candidates for the fresh
metavariable. Agda 2.8.0's tcGetInstances quotes the sorted results
of getInstanceCandidates (Agda.TypeChecking.Unquote and
Agda.TypeChecking.InstanceArguments).

Handle a single projection on a variable without rewrite rules.
Expose a typed hole for checkType unknown. Require the original
environment and an unsolved hole for getInstances. Limit the search
to a closed datatype or record goal and unapplied global candidates
with a rigid result. Compare in reversible trials. Return the empty
list or one definition. Do not guess an order for multiple matches.

Track the last queried hole through reflection checkpoints. When
runSpeculative explicitly discards the state, remove only that new
unsolved query from ordinary settlement before record eta expansion
would introduce more holes. Keep the checks on every other hole and
queue, the escaping value and any committed branch.

Agda 2.8.0 and the checker agree on the projected receiver index, a
single match and an empty result. Both reject a committed unsolved
query. The checker still refuses to return a record containing
functions from the discarded branch in Structures.n-Type.
See the [measurements](../bench/history/2026_12_19_reflected_candidates/README.md).
