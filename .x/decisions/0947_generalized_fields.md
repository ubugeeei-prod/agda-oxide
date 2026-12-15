# Recover projected fields of a generalized variable

At [10bdd8e9](../bench/history/2026_12_13_package_coverage_10bdd8e9/README.md#cubical-after-the-upstream-correction)
the image of a group homomorphism leaves a constraint such as
`snd H = groupstr ?unit ?mul ?inv ?laws`. Binding H explicitly succeeds.
During generalization the variable is represented by a kept metavariable.
After freezing it is rigid, but the ordinary assignment path still
postpones the entire record equation.

Compare the frozen parameter with an eta record by its relevant
fields in either order. When an unknown field is applied to a spine
containing the older parameter exactly once, its solution can select
that slot and replay the projections from the inside out. For any
substitution, applying that solution to the same arguments yields
exactly the requested field. No projection argument needs to be
moved across a binder. Reject applications in the selection path,
which would need their own scope check. Keep the ordinary solution
type checks. Each selection consumes a step and a depth slot.

The [pointed map example](../../agda-oxide/semantics/elab/constraints/generalization.agda)
reduces the example to a dependent pair with a distinguished element.
Safe Agda 2.8.0 with double checking and all four agx modes accept
the image signature. Both reject supplying the source as target.
Agda reports mismatched projections and agx an unsolved constraint.
All four modes check the original 156 definitions in MorphismProperties.
The 153 unifier tests cover both orders, rollback of probes, nested
fields, duplicate slots, non-projection eliminations and resource limits.
The generalization tests include the small positive and negative sources.
This evidence does not prove completeness of higher-order unification.
See the [paired measurement](../bench/history/2026_12_13_generalized_fields/README.md).
