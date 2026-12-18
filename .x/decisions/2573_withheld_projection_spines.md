# Keep projected metavariables opaque during quotation

Equality's Sigma-cong quotes an instance field applied to a function.
The function can close over a withheld result but discard it when reduced.
Before this change the checker stopped on that projection at line 157.

For a non-normalising quote of a projected metavariable, read back the
application. Reject stand-ins in the syntax, including lambda bodies and
annotations, then check the re-evaluated value for captured stand-ins.
An environment check alone missed a retained argument inside a lambda
after readback. Keep the accepted application opaque and leave all
metavariables subject to ordinary solution checks.

The reduced macro and its reflexivity proof pass Agda 2.8.0 and the
release checker. Replacing the discarding function by a postulate keeps
the argument and fails closed in the checker. All 114 metaprogram cases
and the reflection differential passed. Sigma-cong now stops at an
unsolved argument at line 200 and remains outside coverage.

See the [control measurements](../bench/history/2026_12_19_withheld_projection_spines/README.md).
