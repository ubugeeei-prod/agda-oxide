# Preserve structural descent through projections of applied variables

In Mint's environment traversal the recursive call is on
`proj₂ (ρ n) m`. A rigid variable applied to arguments still identifies
the field of the enclosing constructor. Retain the applications on the
receiver when selecting a canonical inductive projection. Do not cross a
prior projection, a coinductive field or an arbitrary computed function.
Neither application nor projection supplies a strict decrease.

Agda 2.8.0 with double checking accepts the tree traversal and rejects
a recursive call that just projects from its applied argument. The
colocated ProjectedBranch proof models the depth of a selected branch.
The release checker accepts Mint's Domain, both MLTT and ascribed
NonCumulative PER, and Unbox Semantics.

See the [control measurements](../bench/history/2026_12_18_applied_record_descent/README.md).
