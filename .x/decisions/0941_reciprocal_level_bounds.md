# Meet reciprocal level bounds across binders

The [applied level rule](0937_applied_level_bounds.md) compares the
variable spines of two level metavariables. The earlier proof
`ReciprocalLevels.antisymmetry` gives equality of two level values.
Identifying the functions that produced those values needs a further
argument.

[AppliedLevelBounds](../../agda-oxide/semantics/core/unify/unify.agda)
models the two metavariables as functions from lists of levels to
levels. Each assignment in the earlier scope must extend to one that
preserves every variable of the common spine. The opposite bound then
holds on the original tuple, even with the join written backwards.
If the spine is distinct, `PatternFragment.unique` lifts agreement on
every assignment to agreement on every tuple of that arity. Conversely,
agreement at that arity satisfies either bound.

In the natural-number interpretation, the first and second projections
satisfy both bounds on exchanged spines and on a repeated variable.
They disagree on the tuple 0, 1. These examples explain why checking
the variables and their order matters.

Agda 2.8.0 with safe mode and double checking and all four safe agx
evaluators checked the specification. It assumes unguarded bounds for
every assignment. It does not verify the pending equation search,
syntactic recognition of spines, assignment or rollback.
