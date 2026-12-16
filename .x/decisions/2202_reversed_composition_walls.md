# Compare reversed composition walls on both faces

In Cubical Mini's `Foundations/Path/Groupoid.agda`, checking a
candidate for the inner `sym` in `∙-cancel-r` wakes an equation on
compositions over the same local carrier. Reversing the path coordinate
swaps the branches of the extent. Comparing walls as unrestricted
functions rejects the instance at 47:63.

For two bare local carriers with the same in-scope variable, recognize
the switched extents `i ∨ ~ i` and `~ i ∨ i`. Require the same interval
variable on both sides, distinct from the carrier. Compare the level,
carrier and extent as usual. Apply the existing face comparison at a
fresh point on each of the two endpoint assignments and check the base.
A flexible system still compares as a whole.

This extends the [single-variable rule](2141_local_composition.md).
The extent is a union of two faces. It does not entail `i ∨ ~ i = i1`
at a generic coordinate. The [applied-carrier cost guard](1038_composition_cost.md)
remains in force. General disjunctions and additional nested
substitutions still need separate resource analysis.

The [wall specification](../../agda-oxide/semantics/core/unify/unify_projected_systems.agda)
proves both endpoint checks are necessary and sufficient for agreement
under reversed branch ordering in its finite selection model. Executable
tests separately check the production conversion and rejection behavior.

[Verification and costs](../bench/history/2026_12_16_reversed_composition_walls/README.md)
