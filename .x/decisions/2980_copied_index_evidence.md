# Infer arguments from the evidence after a copied index

Matching equality in a dependent pair can leave two free heads, a
copy of an earlier variable and a free proof after the matched
constructor. The first two projections alone cannot express an
implicit argument that depends on that proof.

Reuse the bounded tail check at depth three when the first two
heads are still independent. Require the same relevant eta pair,
a live source variable and the exact chain of second projections
of the owner. Retain the two heads on failure. Existing metas,
capture and rewriting keep their previous behavior.

Agda 2.8.0 with `--safe --without-K --double-check` and the checker
infer the final field as a hidden argument to reflexivity. Both
reject a conclusion ending in zero. Graded Type Theory's
`Substitution/Introductions/Universe.agda` passes line 120 in
reference mode. Can the second equality at 200 infer its endpoint
after the first one refines a deeper field?

See the [control measurements](../bench/history/2026_12_21_copied_index_evidence/README.md).
