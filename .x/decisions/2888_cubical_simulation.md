# 2888. Check well-order simulations on upstream Cubical

Revisit the missing imports at fcfb599e0. Woset.Simulation now
checks independently in all four evaluation modes and in Agda 2.8.0.
Add just that source to the upstream ledger. This replay does not
identify which earlier change enabled it.

Data.Ordinal.Properties still stops at the first pattern in `eqsuc`
on line 73. Can the surrounding application supply the type of the
local proof before checking its clauses? Agda accepts Data.Ordinal
including this import. Keep both ordinal sources outside the ledger. See the
[measurements](../bench/history/2026_12_20_cubical_simulation/README.md).
