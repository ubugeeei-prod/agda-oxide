# Preserve the ends of an inferred record path

In Cubical.Categories.Displayed.Functor the associativity proof
infers a path from its application at a fresh point. Applying the
underlying definition there leaves a copattern call. Abstracting
just the call loses both endpoint reductions. Comparing the record
fields would be invalid for a record that disables eta.

When solving a single line, recover the path eliminator from the
declared type of the partial application. Require a rigid projected
definition with the fresh point as its last argument and a non-eta
record result. Keep earlier arguments inside the abstraction. They
can depend on the point. Check both faces and replay the interior
equation read-only inside the assignment trial. Keep rewriting,
operand capture and higher dimensions on their existing paths.

The [checks and measurements](../bench/history/2026_12_13_projected_lines/README.md)
include independently changed endpoints with identical projections.
A separate conversion of transport through the second projection
of a dependent pair remains open at Instances.TotalCategory.Base:88.
