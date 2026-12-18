# Check the graded modality examples individually

The greatest lower bound examples take more than two minutes
on several evaluation modes. Keep the checker's default budgets
and allow a fresh process per mode to finish. Require agreement on
the path and definition count. Compare the source with a pinned
export accepted by Agda 2.8.0 using the pinned standard library.

The [measurements](../bench/history/2026_12_19_graded_examples/README.md)
cover Affine, Linear-or-affine and Linearity. They also record a
separate replay of every path in the complete projects. Counts in
the inventory are cumulative, so the replay does not imply that
every incomplete project was checked on that revision.

Linearity/Examples/Bad/Nr.agda exceeded the external timeout at
540 seconds in the reference process. It stays outside the
successes. Whether the checker can finish it within its internal
budget remains open.
