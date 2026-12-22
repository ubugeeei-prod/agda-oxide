# Recover record arguments from a selected family

A selector can return the first field of a pair whose type family
was applied to two records. Comparing only the unfolded list and
its predicate can constrain the carriers while losing their relations.
The release checker left an implicit argument open on the second
occurrence of the same list projection.

In lossy mode, try the retained field call when its image is physically
the selector result, its head matches the other family and both trailing
arguments there are open. Use the existing rollback trial for the
spines and images. Keep ordinary forcing on failure. Do not open a
suspended field or inspect the discarded proof.

Agda 2.8.0 accepted the small list example and rejected both reversed
parameters and missing evidence with ordinary unification. All four
evaluation modes agree. The larger journal paper still fails at line
733 and remains outside the ledger.

See the [control measurements](../bench/history/2026_12_22_projected_list_families/README.md).
