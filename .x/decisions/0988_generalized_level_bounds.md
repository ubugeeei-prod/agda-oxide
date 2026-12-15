# Reciprocal bounds under generalized parameters

In `Cubical.HITs.FreeGroupoid.GroupoidActions`, the expression at
101:72 constrains an implicit level in both directions. The level of
the generalized type is still a frozen parameter when the two bounds
meet. The other level is an open meta applied to the generalized
parameters and the written binders.

Use the same antisymmetry argument as for local variables in
[the level model](../../agda-oxide/semantics/core/unify/unify.agda).
In the reversed application spine, require a descending prefix of
older, frozen, kept parameters including the proposed solution, then
distinct descending local slots in scope. Charge each step. Compare
parameter identities as well as local slots when finding the opposite
unguarded bound among the first 32 pending equations. Leave projection
to the existing assignment check. A single bound cannot justify a
projection. Arbitrary permutations of generalized parameters remain
outside this rule.

The GeneralizedLevels example checks that the inferred witness reduces
at the supplied level. It does not establish refinement of native
assignment. Agda 2.8.0 with double checking and all four agx modes
agreed on two orders of the reciprocal bounds and rejected three cases
with a repeated bound or a successor. The native tests caught each
of three isolated mutations, relaxing the tail test, reversing frozen
identity equality and allowing a duplicate frozen parameter.

The original 23 definitions now check. The parent module still reaches
the separate square mismatch in Equiv.Properties. See the
[equal-output timing control](../bench/history/2026_12_13_generalized_level_bounds/README.md).
