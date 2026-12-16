# Align unused arguments across projections of one branch

Smith.Normalization defines a single branch of reducePivot-helper by
three fields. Several records export sim. The first field binds the
matrix, the second binds its proof and each uses a wildcard in the
position named by the other.

When forming a mixed copattern lambda, keep the full nonempty list of
field candidates if the name still resolves to precisely that list.
The branch record type selects the projection. Preserve the checks for
shadowing and the original ordering of whole-value clauses.

Align an explicit wildcard with a plain variable only if the name is
absent from every clause that would acquire the binder. Charge each
step and each inspected token. Decline a merge across potentially
capturing local declarations or a difference between constructors.
Field types and exhaustiveness are still checked on the grouped lambda.

Agda 2.8.0 and all four evaluator modes agree on the combined example,
each feature separately, a wrong result, a missing field and a reference
to an out-of-scope name. The source tests check both capture directions.
The [measurements](../bench/history/2026_12_17_mixed_projection_arguments/README.md)
also cover unchanged controls. Alpha-renaming distinct variables and
reconciling different constructor patterns remain out of scope.
