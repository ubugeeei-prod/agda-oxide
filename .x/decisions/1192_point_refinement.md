# 1192. Keep the free carrier after refining a point to a local application

In agda-unimath's `functoriality-loop-spaces`, matching a pointed map
as `(f , refl)` determines the target point as the image of the
source point. Its carrier remains free. The first unresolved implicit
argument was reported on the equational reasoning chain at 118:5.
A direct application of `same : {T : Set} (x : T) → x ≡ x` suffices
to reproduce it.

In the reduction, the hidden target Y has type P, a record with fields
A and a of types Set and A. A postponed equation for the type of
`same (f (a X))` had the form

```text
?T X (pt (A Y) (f (a X))) f = A Y
```

The local application prevents pattern inversion on the left. The
residual field `A Y` is enough to reconstruct this target from X and f.
Extend the [existing projection choice](1064_dependent_fibers.md)
in [Context.meta_term](../../agda-oxide/semantics/elab/scope/context.ml)
to include a rigid head whose outermost elimination is an application.
Keep the existing guards for a fresh metavariable and a first projection
of that same slot. Reapplying an existing metavariable must retain its
previous argument. Bare variables and projections do not take the new
branch. Index refinement and its eta, occurrence and relevance checks
are unchanged.

[PointRefinement](../../agda-oxide/semantics/elab/scope/context.agda)
proves reconstruction of the refined pair and checks inference on
this family of pointed maps. It does not model the native unifier.
Generalizing the projection choice to other record shapes requires
a separate argument about the remaining independent fields.

[Tests, oracle checks and cost](../bench/history/2026_12_14_point_refinement/README.md)
