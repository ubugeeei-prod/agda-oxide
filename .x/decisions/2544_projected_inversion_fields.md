# Recover projected fields in inverted data constructors

Clause inversion can supply a constructor inside another constructor
with an untyped metavariable for a function field. An equation on its
projection needs the function type before ordinary eta expansion can
proceed. Use the constructor telescope in the unindexed data case
to supply missing obligations along that path. Limit each lookahead
to 32 values. Keep eta expansion subject to its existing record checks
and leave every equation and unresolved field for normal checking.

Agda 2.8.0 with `--double-check` and the new checker infer the nested
environment when both projections are used. Both report an unsolved
meta when the second projection is discarded. The metas, clauses,
declarations, abstraction and elab suites passed. In Mint Realizability
the first such environment now expands, but a second one remains open
at line 197. The module is still excluded.

The control used less user CPU and slightly fewer instructions in this
sample. The cost of scanning long queues of projected equations remains
open.

See the [control measurements](../bench/history/2026_12_18_projected_inversion_fields/README.md).
