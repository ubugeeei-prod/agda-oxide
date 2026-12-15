# Meet reciprocal bounds on two applied level metavariables

At Cubical f92da774, `Algebra.Semigroup.Base` line 94 constructs a
descriptor for a binary operation. The trial for `autoDUARel` left
the equation `a ℓ ⊔ b ℓ = a ℓ`. Both sides also had to satisfy the
opposite bound. Unlike the [local case](0923_permuted_level_bounds.md),
both functions here are metavariables.

Require distinct metavariables applied to the same ordered sequence
of distinct in-scope variables. Charge the linear comparison to the
step budget. The existing search still requires a reciprocal equation
among the first 32 pending equations and skips guarded equations. Use
ordinary unification to equate the two levels. Keep the checks for
unsettled constraints and the rollback behavior of `catchTC`.

The [Agda example](../../agda-oxide/semantics/core/unify/unify.agda) in
`ReciprocalLevels` asks for two unknown levels whose maximum equals
each of them and a supplied level. Under Agda 2.8.0 with safe double
checking and all four agx evaluators, the inferred second level
computes to the supplied level. At 2575390b the reduced example left
an unsolved implicit argument. Native tests check rollback, changed
arguments, unequal arity, repetition, nonvariables, differing order
and guarded constraints.

Agda and all four agx modes check the original Semigroup.Base
(81 definitions). Monoid.Base still reaches an unsolved implicit
argument on line 116. [Paired control](../bench/history/2026_12_13_applied_level_bounds/README.md)
