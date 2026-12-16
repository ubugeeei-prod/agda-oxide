# 2214. Recover argument types through rigid projections

In Equality's `T-irr` proof the carrier of a relation is the unit
record when the condition is true. The relation is projected through
another record from a local function application. Ordinary comparison
reaches two distinct variables. The typed retry used to stop at the
first projection, before it could see that the variables have a
singleton type.

Pass the local head's slot through typed comparison of its eliminations.
For two identical projections, first check the receiver applications at
their declared argument types. Require a defined record with the given
field number and projection identity and exactly its parameters. Apply
these parameters to the projection type, check the receiver domain and
instantiate the codomain with the original neutral receiver. Continue
comparing arguments at the recovered type. This uses the existing
singleton rule only for the arguments. The outer records can disable
eta equality. Each projection costs a step and one depth slot. Global
and blocked heads keep their existing comparison.

The [Agda witness](../../agda-oxide/semantics/core/unify/unify_arguments.agda)
uses a relation projected from a parameterized record under a variable
applied to zero. Agda 2.8.0 with `--no-libraries --double-check` and
Ag2O both accept it. Reduced tests turn off eta for the carrier, change
the receiver head or change the selected field. Both implementations
reject all three. Native tests cover these variations. The witness
establishes the equality at the source level.

[Equivalent-result timings and downstream checks](../bench/history/2026_12_16_projected_argument_types/README.md)
