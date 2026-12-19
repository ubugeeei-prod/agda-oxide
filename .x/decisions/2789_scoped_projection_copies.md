# 2789. Identify reexports of the same scoped projection

A record can open a field of a nested record, rename one of its
projections and export it as a method. Applying the enclosing module
can give that method two copy IDs, one for the direct export and one
for the name opened through the applied record.

When matching such a projection against a receiver, follow the copy
chain only while the scoped record is the same. Charge each link to
the existing work budget. Use the original scoped method to group
matches and retain the selected candidate for elaboration. Following
the chain all the way to the inner field would also collapse methods
on two different fields of the same record.

Agda 2.8.0 and Ag2O agree on both examples in the head elimination
suite. Reopening the same method succeeds. Renaming two distinct
methods to the same spelling remains ambiguous. The previous build
also rejected the first case as ambiguous.

See the [package checks and control](../bench/history/2026_12_19_cubical_mini_displayed_univalence/README.md).
