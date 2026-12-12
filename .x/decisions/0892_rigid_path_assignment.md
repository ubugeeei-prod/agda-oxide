# Infer a path at a call stuck on a variable

The groupoid eliminator of propositional truncation compares an
unknown cube edge at a fresh interval variable with the eliminator
applied to a generic truncation. Both calls are blocked. Waiting for
the argument to become a constructor leaves the edge unsolved.

Allow [path assignment](0844_nested_path_assignment.md) in either
direction when the opposite call is rigidly stuck. Keep the full
scope, occurrence and face checks inside the trial. The new cases
exclude calls waiting for another metavariable or missing clauses.

The safe reduction in metas_test.ml passes Agda 2.8.0 with double
checking and agx. Replacing either occurrence of step n at the edge
by n is rejected by both. Agda reports unequal terms and agx leaves
the metavariable unsolved after rollback. The unchanged upstream
Cubical.HITs.PropositionalTruncation.Properties at f92da774 now
checks all 163 definitions. This result applies to the separate
upstream comparison. The v0.9 fixture is unchanged.
[Measurements](../bench/history/2026_12_13_nested_path_splits/README.md#path-inference-at-a-stuck-call).
