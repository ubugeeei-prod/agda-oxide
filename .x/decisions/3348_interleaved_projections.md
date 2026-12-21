# 3348. Keep earlier projections visible in interleaved copatterns

When a field spans both sides of a sibling clause, its earlier
projections may be needed by that sibling. For a non-coinductive
lazy record without eta, inspect the tree after the binders.
Require exactly one direct clause per projection in declaration
order. Hide the helpers for the later clauses while checking
the sibling. If this order or shape is unclear, hide the entire
field as before. Keep the coverage and termination checks.

How should reordered inner fields preserve source visibility? See the
[measurements](../bench/history/2026_12_21_interleaved_projections/README.md).
