# 2149. Recover the next binder from an instance index

A field application can return a family whose first index determines if
it takes another argument. In Cubical Mini's `Foundations.Notation.Underlying`,
the projection in `f # x` has type `MPi m Arg …` after consuming `f`.
The local instance `Funlike ur F A B` determines `m`, but the blocker is
the implicit modality metavariable. Looking up just the blocker as an
instance misses the evidence already applied to the projection.

Keep the existing direct lookup first. For a remaining blocked result
type, inspect only arguments of this application. Require a pending,
relevant instance with a class argument directly blocked on the same
metavariable. Run ordinary instance search in its captured context and
retry the application only after the instance succeeds and the index has
a solution. Charge the traversal to the existing work budget.

The equation in `instances.agda` identifies the selected projection with
the explicit field application. Pinned Agda 2.8.0 with `--double-check`
and all four local evaluator modes accepted the equation and two reduced
examples, one in a term and one in a type. Five negative variants kept
failing, covering a non-function family, duplicate witnesses, missing
evidence in two scopes and a wrong operand type. A further mixed pair
of true and false witnesses succeeds upstream and remains unresolved
locally. The implementation makes no new choice among candidates.
Lint and the instances, expression, elab and metas suites passed.

Together with the signature warning traversal into application arguments,
the unchanged `Foundations/Notation/Underlying.agda` and
`Foundations/Notation/Isomorphism.agda` passed reference, cached, native
and projection checks with one job and default limits. Both also passed
ordinary Agda 2.8.0 checks with the fixture library options.

The [direct instance control](../bench/history/2026_12_16_instance_index/README.md)
records equivalent output and the observed cost.
