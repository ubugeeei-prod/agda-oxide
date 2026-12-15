# Refine the point of a nested eta record

The [coherence proof for H-space morphisms](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/structured-types/morphisms-h-spaces.lagda.md#L223)
matches a pointed map as `(f , refl)`. This asks the index checker
to set the point of the target space to the image of the source point.
Writing `base n` for the first field of the target, the equation is
`point (base n) ≡ f x`. The map has type `A → Carrier (base n)`, so
the target occurs in its type. The carrier precedes the point in the
inner record and survives this refinement.

Extend [index splitting](../../agda-oxide/semantics/elab/constraints/indices.ml)
for this equation in either orientation. Require an unrefined flexible
slot and its first projection, followed by the second projection of a
defined two-field eta record. Preserve the first inner field. Use the
existing outer field refinement to validate that projection and record
eta, retain the remaining fields and refresh the dependent telescope.

Require a single application of a distinct local function. Check its
codomain at a fresh variable. It must reduce to the two first projections
of the same slot, agree with the point type and match any supplied index
domain. Check the function domain and actual argument separately for
metavariables and dependencies through the types of free variables.
This permits the one earlier projection in the codomain without allowing
the argument to depend on the point being solved. Preserve quantity and
relevance checks. No injectivity of the function or its argument is used.

[NestedPoint.keep](../../agda-oxide/semantics/elab/constraints/indices.agda)
specifies the transport of a dependent outer field and `keep-β` gives
its computation rule. The [native tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
exercise both equation orientations, payload preservation and the
restrictions on eta, dependencies and repeated reflexive splits.
The model covers the example and leaves general solver correctness open.

[Upstream examples and measurements](../bench/history/2026_12_15_nested_point/README.md)
include an erased point that Agda can refine. This rule deliberately
leaves erased projections undecided.
