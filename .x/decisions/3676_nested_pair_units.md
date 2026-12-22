# Infer projections through nested pairs ending in eta units

A nested pair can encode a fixed-length vector. Its empty tail
contributes no variables to the inverse, including when one unary
eta record wraps the empty eta record. Check the completed declaration,
constructor identity and exact projection count at each such leaf.
Keep the existing path and branching bounds, disjointness checks and
the requirement that the nested pairs have the same constructor.

Agda 2.8.0 with double checking accepted the two inferred projections,
a flat pair and an explicit solution. The previous checker left both
nested cases unsolved. All four modes now check all four examples.
An inconsistent result still fails conversion. The focused suites
passed 59 rename, 427 unification and 230 expression cases, and the
incremental check passed 9,402 native tests and 477 safe specifications.
Host sleep affected one wall time in the second Substitution series.

Equality's Nat.Wrapper still stops at 187:5. How should inference use
the equation where both fields are applications to projections of a
fresh variable? No package totals change.

See the [control measurements](../bench/history/2026_12_23_nested_pair_units/README.md).
