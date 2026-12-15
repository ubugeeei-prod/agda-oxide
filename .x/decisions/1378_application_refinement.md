# Keep the dependent witness after a local call fixes the first field

The [set presentation proof](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation/set-presented-types.lagda.md#L170)
matches two reflexivity proofs inside a lambda. Each split determines
the first component of a dependent pair. The second component remains
a free witness. A fresh implicit argument saw both reconstructed pairs
in its argument list, including `(f (inl x) , pr2 p)`. The applied
function is already available in the local context. The solver could
not invert the extra copy of the call inside this argument.

Extend [Context.meta_term](../../agda-oxide/semantics/elab/scope/context.ml)
at the [list refinement](1207_list_refinement.md) case. Recognize the
same rigid application as in [point refinement](1192_point_refinement.md)
when it fixes the first field. Supply the second projection only when
the slot is accessible, the metavariable is fresh and the projection
belongs to that exact slot. This narrows the information supplied to
inference. It adds no equation, assumes no injectivity of the local
function and leaves the erasure, escape and conversion checks intact.

[ApplicationRefinement.rebuild](../../agda-oxide/semantics/elab/scope/context.agda)
proves reconstruction from the first-field equation and a dependent
witness. It specifies the pair law. [Context tests](../../agda-oxide/semantics/elab/scope/context_test.ml)
inspect the actual arguments, including the different-owner and
pre-existing metavariable cases. [Elaboration tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml)
check dependent inference through one and two slots and reject a
different witness or a different application. More general record
telescopes remain open.

[Oracle comparisons, costs and newly checked files](../bench/history/2026_12_14_application_refinement/README.md)
