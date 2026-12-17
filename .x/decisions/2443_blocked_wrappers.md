# Comparing distinct wrappers of one recursor

In Cubical.Homotopy.Group.Join the middle paths of the multiplication
and inverse proofs compare two wrappers whose images are stuck on the
same truncation recursor. Neither wrapper has to be the recursor itself.
Retain the [existing trial](2332_retained_fold_wrappers.md) for the
same checked head, distinct retained names, application spines, one
rigid blocker and one metavariable blocker. Drop the requirement that
one wrapper be named after its image. Keep all projection, rewriting,
operand capture and lossy-mode guards. The trial still rolls back if
the arguments postpone or the original images fail conversion.

Agda 2.8.0 with double checking and all four release modes agree on
six probes using a non-injective predecessor. Both wrapper orders
and the explicit argument pass. A changed endpoint, an unrelated
function and omission of lossy mode with an inferred argument fail.
The pragmas, primitives differential, metas, level differential,
expression and unification suites passed 702 cases.

The prefix of Join through line 281 now checks in all four modes.
The full root still exhausts the per-module budget. Leave it uncounted.

See the [control measurements](../bench/history/2026_12_18_blocked_wrappers/README.md).
