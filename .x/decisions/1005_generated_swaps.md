# Let a generated local signature determine a pair pattern

The [corner-only copy of Cubical v0.9](../bench/history/2026_12_13_package_coverage_b15d08d6/README.md#isolated-corner-correction)
uses `unquoteDecl` to define the local equivalence `boringSwap` in
Functions.Embedding. Both directions exchange the middle components of
a dependent pair. Checking the first lambda immediately specializes
its output family to projections of the input. The enclosing expression
supplies the independently quantified target.

For local types in Cubical compile-time mode, let an unannotated
explicit pattern lambda wait when its function telescope is still
open. Reuse the existing lambda obligation and lexical scope. At the
[final local projection definition](0709_local_generated_signatures.md),
retry ready obligations after checking the use and before replaying
the projection bodies. Keep the generated callbacks hidden during this
retry. Unresolved obligations still belong to the declaration. A term
that cannot be reflected is still refused.

This follows the order used for [macro operands](0866_reflected_copatterns.md).
The [permutation proof](0863_reflected_pair_permutation.md) covers the two
functions. The [tests](../../agda-oxide/semantics/elab/reflection/metaprograms_test.ml)
also exercise declaration, quotation, replay and reduction. Agda 2.8.0
and all four agx modes accept the round trip and reject an inverse
returning a value of `Q e` where `G e` is required.

[Measurements and mutation checks](../bench/history/2026_12_13_generated_swaps/README.md)
include the next failures on the modified copy. Keep the original
endpoint check and the pinned package counts separate.
