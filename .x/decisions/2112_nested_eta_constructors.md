# Refine a nested eta field with a nullary constructor

In [agda-unimath's diagonal fiber](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/diagonals-of-maps.lagda.md#L45-L68)
the pullback is a pair of points with a path between their images.
The first `refl` identifies the second point with the first through
[the earlier sibling rule](2081_nested_eta_sibling_refinements.md).
The next `refl` should determine the remaining path. Ag2O stopped
at that second match because the path projects through two pairs.

Allow either orientation of the equation between the nested projection
of a flexible slot and a constructor with no fields. Check both record
types for eta equality, field identity and relevance. Reject erased
projections and use the ordinary run-time usability check. Recover the
inner field type in the already refined telescope. Instantiate the
constructor signature at the field type's parameters and compare its
whole result, including indices, with the field type. Reuse that check
for an existing single-projection solution.

Rebuild the inner record first, then the outer one. Reuse every
unaffected field, including earlier solutions. Context renewal makes
both substitutions available to later equations. In particular a
repeated match on the solved path still faces the ordinary restriction
on eliminating reflexive equations without K.

[The executable tests](../../agda-oxide/semantics/elab/constraints/index_unification_test.ml)
cover the diagonal reconstruction and its reduction law, both equation
orientations, a wrong motive, repeated elimination and independent
no-eta controls for the two records. Constructors with their own
fields would require a dependency check on the supplied arguments.
This rule does not extend to them.

[Package and equal-output checks](../bench/history/2026_12_16_nested_eta_constructors/README.md)
