# 2365. Inspect solved arguments while discovering recursive components

A clause can mention its group directly and also contain a large inferred
proof that uses only earlier definitions. The whole-clause preflight then
reports a possible call. Instantiating every solution in the clause exhausted
the default checking budget even before reaching the later declarations of
`Cubical.ZCohomology.Groups.Torus`.

In the existing Cubical fast path, scan the syntax to find whole applications
headed by solved metavariables. Evaluate those applications under the same
rigid variables as `Unify.instantiate_solved`. Collect definition heads during
readback. Apply the earlier-definition test again to individual subvalues
before opening their binders. A possibly flexible head triggers the ordinary
quotation walk. Keep the original instance terms in the graph and retain full
instantiation with rewriting or operand capture.

During size comparison, only calls inside the active component contribute
matrices. A previously confirmed component cannot reach this one. Inspect
each projected leaf separately, still inspect arguments, and never eliminate
a possible inline expansion on this basis. No result survives the group.

The [model](../../agda-oxide/semantics/elab/datatypes/termination_terms.agda)
checks the mark contributed by the arguments of a completed head. It assumes
the classification of the head. The executable test checks decreasing and
non-decreasing mutual calls beside an earlier identity with and without
`INLINE`. Agda 2.8.0 and all four evaluators agree on the four verdicts.

[Measurements](../bench/history/2026_12_17_termination_members/README.md)
include the remaining resource limits. The original roots still need work.
