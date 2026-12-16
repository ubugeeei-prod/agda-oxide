# Settle path equations before another instance pass

A projection can require a duality instance before its argument
determines whether the relation is a path. In Cubical Mini's
`Foundations/Path/Groupoid.agda`, another witness first supplies the
homogeneous relation in `∙-inv-o (sym p)`. The existing equations
then determine its carrier. Committing a dependent reversal too early
leaves the carrier expressed as the endpoint of a fresh family.

When a Cubical application makes progress on instance search and still
has pending instances and equations, retry those equations before the
next pass. Propagate mismatches and keep undecided equations. Declaration
settlement already alternates passes and retries. Both paths use the
same budgeted unifier and require every metavariable to be solved.

Pruning a line from an equation `F i = F i0` would be too broad.
Agda 2.8.0 leaves that constraint unsolved in a standalone example
with a hidden family, a value at its first endpoint and an identity
function into that same endpoint. Keep this case unresolved.

The open issue at 47:63 is independent. It also occurs with the
earlier use of `sym` specialized to the primitive path reversal.

[Verification and costs](../bench/history/2026_12_16_pending_path_equations/README.md)
