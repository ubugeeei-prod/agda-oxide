# Expose a shared binder while a projection waits

In Cubical Mini's `Meta.Reflection.Subst`, the two function actions and
the effect map all expose the ordinary binder. Comparing the effect
map can block on the unknown effect in the type of `pure`.

Read a closed nullary constructor from each surviving trial, including
those with outstanding equations. Stop on any unknown or disagreement.
Only the common constructor escapes rollback. The application still
needs the full instance and all its premises after checking the operand.

Agda 2.8.0 accepts the reduced projection example and rejects both
missing-effect variants. The previous release stopped at the binder
on the positive case. This change gets past line 123 of the pinned
module. A separate blocked do binder remains at line 206.

Mean user CPU increased by 5 ms on the substitution control. Peak
resident size rose by 416 KiB on the fibration control.

See the [control measurements](../bench/history/2026_12_19_waiting_binder_index/README.md).
