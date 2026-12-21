# Reduce one allowed record projection

The standard-library-meta solver builds a constructor and asks
`withReduceDefs` to unfold a single projection. For a direct `reduce`
request, check the entire application, including the discarded fields.
Require the original relevant projection, its matching constructor and
a different bare definition as the selected field. Quote that name
without unfolding it. Keep the existing exclusion rules separate.

The safe Agda witness returns the name of the second field. Native
tests also reject the wrong name, a different allowed projection and
an ill-typed first argument. A name comparison now blocks
`Tactic.Solver.Ring` on the first projected operator. Can a consumer
decide equality of a pair of name words without observing the numeric
codes? Keep the module outside the coverage count.

See the [measurements](../bench/history/2026_12_21_selected_projection/README.md).
