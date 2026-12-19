# A forward declaration in a case motive

The [control](controls.tsv) repeats two ABBA sequences with the release
checker at `708284c78` and the [pending motive change](../../../decisions/2673_pending_case_motive.md).
Each process checked ten definitions of Cubical Mini Data.Nat.Path
using reference evaluation with one worker, default limits and the
manifest root. Mean user time changed from 1.570 to 1.550 seconds.
Maximum RSS grew from 130,809,856 to 131,235,840 bytes. Other package
checks ran concurrently.

The head, definition, metavariable, elaboration, clause, declaration
and pattern suites passed. The reduced forward declaration checks,
but Cubical Mini Data.Reflection.Instances.Discrete still encounters
an ambiguous constructor at 427:30. The count is unchanged.
