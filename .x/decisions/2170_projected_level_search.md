# Resolve projected function types at written levels

[Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L60-L83)
uses a projected Π notation in the type of `f`. Applying `f` in the
same signature needs the projection to expose a binder. Instance
search normally waits for generalization so a candidate cannot
specialize a written variable.

Only retry a waiting, relevant projection when the signature has
introduced plain written levels. Match the created metas to the
written variables pairwise. Exclude annotated binders, dependencies
and previously solved variables. Freeze the levels and search in
the saved scope, retaining the original obligation. Candidate
collection can depend on a previous projected carrier. Visit the
existing earlier projections once and restrict this retry to the
same signature. The final search after generalization must agree
with any provisional witness.

Restoring the levels after the first search allowed a delayed
equation to specialize a level to zero. The retained implementation
keeps levels rigid until generalization abstracts them. The
[regression test](../../agda-oxide/semantics/elab/constraints/instances_test.ml)
rejects a candidate that only works at zero and a pair of ambiguous
candidates. Mixed telescopes and open dependencies remain deferred.

[Checks and costs](../bench/history/2026_12_16_projected_level_search/README.md)
