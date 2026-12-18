# Recognize applied projections in eta prefixes

The right identity proof in Equality's `Monad.agda` leaves an
underscore under a congruence lambda. The endpoint supplies
`λ x → r .raw-monad .return A x`. Dropping the final argument exposed
the type argument, so the old test missed the projection.

Look through applications for a projection on a rigid variable, charging
a step for each argument. Keep the existing check for free occurrences
in the entire prefix. Neither the receiver nor any argument before the
eta suffix can depend on the removed binder. Tests cover both escape
positions and an independent index.

The pinned module now passes all four modes. The control mean user CPU
rose from 0.9925 to 1.1025 seconds during parallel checks. The function
universe mean changed from 2.3375 to 2.2325 seconds. The samples vary
with load and do not demonstrate a speedup.

See the [control measurements](../bench/history/2026_12_19_applied_projection_prefix/README.md).
