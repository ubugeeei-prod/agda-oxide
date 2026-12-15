# Refine a record field from a nested projection

At [transitive higher group actions, line 202](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/higher-group-theory/transitive-higher-group-actions.lagda.md#L202),
matching `refl` requires solving `pr1 p ≡ pr2 (pr1 G)` in an inner
lambda. The left projection can be refined by record eta. The right
side supplies a value directly, so the split needs no information
about the other fields of `G`.

Extend [index unification](../../agda-oxide/semantics/elab/constraints/indices.ml)
to recognize either orientation. Require a single projection of a
flexible slot and exactly two projections of a different slot.
Reject an erased or irrelevant source slot or projection. Pass the
whole nested projection to the existing field solver. It checks eta
and field identity on the record being refined, compares the inferred
field type against the required type, tests dependencies through the
context and checks runtime usability. Reconstruct only the selected
record with the remaining fields unchanged. No injectivity assumption
about projections is needed. The other record need not support eta.

[The Agda model](../../agda-oxide/semantics/elab/constraints/indices.agda)
checks a dependent payload after the tag is determined by two
projections, and `NestedField.keep-β` shows which payload is returned.
These laws specify the example. The [native cases](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
exercise field selection, both orientations, no-eta rejection and
the prohibition on repeated reflexive splits under `--without-K`.

[The comparison](../bench/history/2026_12_14_nested_projection/README.md)
includes guarded cases still rejected by the checker. Refining two
fields of the same slot and solving for a projection beneath another
projection remain open.
