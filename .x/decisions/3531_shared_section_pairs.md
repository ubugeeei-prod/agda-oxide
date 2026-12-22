# Check the first field before deferring a shared section

In the equality chain for ordinal exponentiation in
`Ordinals/Exponentiation/Taboos.lagda`, comparing the products at the
end of the chain expanded a well-order proof before its carrier's
universe was known. A reference trace spent 31,133,736 steps comparing
the two products and added 413 constraints. Deferring the whole call
immediately also lost the carrier's information for instance search.

After ordinary call comparison fails and exposes a solved alias, look
for two calls to the same completed builder of an eta pair. Require a
binary universe join opposite a rigid level and a section applied to
a record in the matching argument context. Check the first fields in
the usual order. When that comparison adds constraints and both sides
now depend on the same open section, queue the original equation. Its
retry can wait while that section remains open. Otherwise compare the
second fields as usual. No equation is discharged by the shared head.

The regression checks both orientations in all four modes. The first
field solves the alias, an early retry retains the pair, and after
settlement a mismatch confined to the second field fails. On the
pinned file the corresponding comparison now takes at most 300,000
steps in the reference trace. This trace also probes the later local
record split and uses a GC space overhead of 25. No additional package path is counted.

See the [control measurements](../bench/history/2026_12_22_shared_section_pairs/README.md).
