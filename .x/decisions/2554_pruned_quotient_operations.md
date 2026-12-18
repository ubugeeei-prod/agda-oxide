# Recover quotient operations after pruning section arguments

In TypeTopology Groups.Free, the local product retains a parameter
which the body of quotient induction cannot use. Its image applies
an abstract binary operation to a relation pair and neutral projections
of the quotient structure. The left and right unit laws need a single
projection. The inverse laws need a chain of projections.

After the original lossy call fails the scope check, retry an application
blocked by its own definition, a two-field eta record or a rigid field
with further eliminations. Preserve the opaque head. Rename every
argument and projection under the same inverse. Rewriting and operand
capture remain excluded. The regression covers the complete nested
image and rejects both a dropped variable and a circular argument.

All 42 renaming cases passed. The pinned file advances from line 1019
to an unresolved implicit argument at line 1766. Agda 2.8.0 accepts
the whole file. This change adds no paths. Mean user CPU rose from
0.9450 to 0.9925 seconds in the concurrent control runs.

See the [control measurements](../bench/history/2026_12_18_pruned_quotient_operations/README.md).
