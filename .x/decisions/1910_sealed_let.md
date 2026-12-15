# 1910. Infer holes in expression-local let annotations

Graded.Derived.Sigma line 336 annotates a local proof with a usage
context inferred from the proof. An opaque enclosing definition led the
signature check to reject that context before seeing the proof.

A let belongs to the enclosing expression. The local block hook sets
shadowing for a let and clears it for a where helper. Apply the same
distinction already used for a let without an annotation to the early
sealed-signature check. Leave the deferred range with the existing clause
checker. The enclosing check must still discharge unsolved metavariables.
No change to unfolding or sealing is needed.

In each of abstract and opaque blocks, Agda 2.8.0 --safe --without-K
--double-check and all four evaluators accept an unannotated let, an
inferred type and an equality index inferred from refl. All reject a
Boolean proof, an unresolved equality and a where declaration attempting
to infer its sealed signature from the body. Agda reports an unsolved
constraint for that where case while Ag2O keeps its earlier missing
signature diagnostic. The elaboration run reported 1,701 cases across
78 groups, including both 3,000-input declaration differential checks.

[Timing and package evidence](../bench/history/2026_12_15_sealed_let/README.md)
