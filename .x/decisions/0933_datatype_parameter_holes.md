# Let constructors determine a shared parameter annotation

At line 47 of `Relation.Binary.Reasoning.MultiSetoid`, the declaration
`data IsRelatedTo (x y : _) : Set (a ⊔ ℓ)` leaves the common type of
`x` and `y` to the constructor argument `x ≈ y`. Checking every
explicit parameter type at the header rejected this declaration.

Use the [existing deferred header range](0616_untyped_data_parameters.md)
when the entire annotation is an underscore, including a parenthesized
one. The telescope still creates one typed metavariable for the group.
Distinct annotations retain independent holes. After the constructor
checks the datatype must discharge the header range, even for an empty
datatype or a definition following a separate signature. A later use
cannot supply a missing solution. The treatment of interaction goals
and compound annotations stays unchanged.

Agda 2.8.0 and agx both accept a constructor that fixes a shared
annotation through one parameter, separate holes with different types,
and a separately declared header. Both reject conflicting constructors,
reversed parameters, an unknown annotation, an interaction goal and a
constructor outside the declared universe. The `start-proof` witness
in `datatypes.agda` computes with the inferred relation parameters.

At standard library revision `2a5a0dec0`, both roots used to stop at
the same underscore. `Relation.Binary.Reasoning.MultiSetoid` now
checks 47 definitions and `Algebra.Module.Morphism.ModuleHomomorphism`
checks 420.

[Paired datatype checks](../bench/history/2026_12_13_datatype_parameter_holes/README.md)
