# 3468. Reuse fresh field types in direct unindexed splits

The first sum pattern of the local trichotomy proof opens a
constructor field whose type contains the whole ordinal comparison.
A sample and a trace of `Context.refine` located the expansion in
re-evaluation of the newly opened field.

When the first flexible argument is also the most recently
introduced one, an unindexed constructor gets its field types
from the parameters of that argument and preceding fields. The
parameters precede the scrutinee. There are no index equations
to substitute. Reuse the types on this direct split in the existing
short ordinary contexts. Still substitute in the environment and
refresh the target. Partial, indexed, Cubical and later splits
retain their existing checks.

The regression checks the accepted index, an incorrect one, a
missing argument and resource exhaustion. Can the same dependency
criterion be established for a split after other arguments? See the
[measurements](../bench/history/2026_12_22_direct_split_fields/README.md).
