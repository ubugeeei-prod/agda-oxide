# 2754. Retry families applied to projections of recursive calls

Cubical Mini's any-ap maps both fields of the pair returned by
the recursive call. The result family can ignore both fields when
their producer splits on a variable absent from the expected type.
The split is unavailable until the function has been installed.

For the last transparent owner, include an unguarded family equation
applied to a projection of its own pending call in the existing group
retry. Check the full range again before termination. Leave the
unifier's rules for discarding arguments unchanged. A pending call
may still reduce to a constructor or use all its arguments.

Agda 2.8.0 and the release checker accept the reduced map with a spare
argument and reject it without one. Two existing eliminator negatives
now report the mismatch at the supplied field, as upstream does for
the swapped indices and the extra successor. The two cases lacking a
spare argument still report unresolved inference.
See the [package result](../bench/history/2026_12_19_cubical_mini_inductive_any/README.md).
