# Preserve erasure when inferring a lambda domain

When checking an unannotated lambda against an unknown function
type, the checker used an unrestricted binder even when the source
explicitly specified quantity zero. Checking the same lambda against
that newly inferred type then failed at its own binder.

Carry the written erasure into the provisional function type.
When the type is already known the usual quantity checks still apply.
The body runs in the extended context, so an erased variable cannot
escape through the result. The tests exercise both paths.

In Equality's Erased.Level-1 this resolves the first lambda at line
530. The later application of the unknown function in the congruence
argument still needs its actual domain.

See the [control measurements](../bench/history/2026_12_21_inferred_erased_binder/README.md).
