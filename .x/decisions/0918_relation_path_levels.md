# Infer a relation level inside a path family

At `c86edecf`, line 75 of `Cubical.Relation.Binary.Properties`
on the corrected upstream checkout left two unknowns. The relation
family `λ i → A i → A i → Set _` has to live in a fixed universe.
The resulting level equation is `?p Γ = a ⊔ lsuc (?b Γ i)`. The
endpoint equations both give the same relation level, but their
last arguments are interval endpoints, so neither is a pattern.

The [sort restriction](0532_prune_level_metavariables_in_sorts.md)
already descends through maxima inside a sort. Apply it to a direct
level equation with this shape. Require the two metas to be distinct,
their arguments to be the complete contexts differing by one final
binder, and the rigid level to belong to the outer context. This
removes only the inner argument. The endpoints still have to determine
the relation level and agree on it. A trial allowing arbitrary maxima
regressed `Structures.Pointed` at 26:25. Keep the test for an unshifted
bound and retain the ordinary freezing and scope checks.

The safe `RelationLevels` example models the two endpoints with a
datatype and checks the inferred family against its explicit version.
Agda 2.8.0 with double checking and all four agx evaluators agree on
the proof, the reduced Cubical path aliases and the failures with
different endpoint levels, a wrong outer universe or unconstrained
endpoints.

Agda and all four evaluators check the unchanged upstream
`Relation.Binary.Properties` at Cubical `f92da774`. agx checks
59 definitions. The reference evaluator also accepts `Relation.Binary`,
`Displayed.Base` and `Displayed.Properties` and retains `Structures.Pointed`.
`Algebra.Ring.Quotient` reaches the named where module at
`HITs.SetQuotients.Properties` 82:41. See the
[paired checks](../bench/history/2026_12_13_relation_path_levels/README.md).
