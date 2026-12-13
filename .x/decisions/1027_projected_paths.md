# Check projected paths at their boundaries

A generic argument can block the comparison of a function field at an
endpoint. When its compiled clauses split on the first natural argument,
compare the two sides at zero and at successor of a fresh variable.
Instantiate the codomain separately for each. Require both branches,
the exact binder slot and an irrefutable prefix. Keep the general
comparison for other splits. This handles the M-type coalgebra path.

When a path constructor gives a coordinate a local name, restrict the
original interval slot. Require a direct alias to an earlier rigid
variable still bound to itself. Reapplying a face restriction to a
coordinate already fixed at an endpoint remains unsupported. Check
intersections using the same slot as the face itself.

A projection on the result of a neutral recursive path preserves its
interval application. For pruning, look through those projections
under the [existing blocking conditions](0697_recursive_path_congruence.md).
Do not infer dependence on ordinary arguments. This resolves the
overloaded successor at Data.Fin.Properties line 601.

Agda 2.8.0 and agx agree on reduced positive examples and reject
wrong endpoints, inconsistent intersections and a recursive call
at the wrong index. See the [upstream results](../bench/history/2026_12_13_projected_paths/README.md).
