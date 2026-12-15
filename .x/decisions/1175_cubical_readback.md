# Recognize rebuilt lambdas in cubical readback tables

In `Cubical.Algebra.Group.GroupPath`, closing and reopening a line can
allocate a new lambda around the same binder, body and environment.
[The line reader](1138_lambda_wrappers.md) already shares completed
reads of such wrappers. The primary slots of the larger readback table
still required the wrapper itself to be identical. This repeated the
work when reading a value into syntax or checking for occurrences.

For cubical sibling and face tables use the line reader's identity
check on a hit at the same binder level. Apply the same check to the
sibling overflow entry. All three components of a rebuilt lambda must
match by physical identity. Other values still require object identity.
The primary-only policy keeps its original lookup. No comparison forces
a capture, and no entry survives the traversal that produced it.
Capacity, probe bounds and the threshold for allocating a table stay
unchanged.

[The evaluator tests](../../agda-oxide/semantics/core/eval/eval_test.ml)
check that the completed term is shared and force hash collisions with
a different binder, body, environment and level. They also check that
the primary-only table treats rebuilt wrappers as distinct.

[Measurements](../bench/history/2026_12_14_cubical_readback/README.md)
use the same complete prefix before and after. The outstanding cost of
later transport comparisons still blocks the whole module and its
importers. A separate experiment retained family calls when closing a
dependent pair's second component. It saved work in the first part but
made the next path more expensive, so it was discarded.
