# Comparing a case motive before the branches

The [two ABBA runs](controls.tsv) compare the production sources at
`00fb946c2` with the [case motive change](../../../decisions/2672_case_motive.md).
All eight fresh release processes checked the same ten definitions
of Cubical Mini Data.Nat.Path in reference mode, one worker, manifest
root and default budgets. Mean user time was 1.448 seconds before and
1.445 after. Peak RSS was 130,826,240 and 130,760,704 bytes. Concurrent
package checks limit timing precision.

The reduced cases pass. Data.Reflection.Instances.Discrete still stops
at line 427 with a forward declaration. The count is unchanged.
