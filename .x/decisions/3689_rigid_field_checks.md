# Reuse a completed rigid field check during settlement

A diagnostic run of TypeTopology's Circle.Induction showed the same
transport field costing 52,107 steps on each successful comparison.
The equation changed neither the store nor the pending equations.
Solving an unrelated metavariable brought its parent back for another
pass. Reuse a completed comparison for the same field of that parent
in unique inference outside faces. Require a completed rigid head
with arguments and a named expected type. Use the existing parent
witness and the 16,384-step admission threshold of the local field
checks. Leave the 65,536-step threshold for function calls unchanged.

Keep checking flexible and undefined blockers, provisional definitions
and comparisons that change the store. The test in all four modes
exercises a failed comparison, a changed prefix and a retraction.
The focused run passed 204 metas cases and the level differential.
The incremental check passed 8,836 native tests and 477 specifications.

The release still exhausted the default budget in Circle.Induction
at 219:5 with one job, reference evaluation and `OCAMLRUNPARAM=o=25`
(112.16 user seconds, 1,433,862,144 bytes peak RSS). No inventory
change. Which other operations revisit the same parent?

See the [control measurements](../bench/history/2026_12_23_rigid_field_checks/README.md).
