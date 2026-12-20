# 2880. Check the construction and exports of the Rezk completion

A fresh check of the remaining upstream Cubical files reached
RezkCompletion.Construction. Recheck the public module separately
because its imports must elaborate together even though it adds no
local definitions. Base was already present in the cumulative ledger.

Both files agree with Agda 2.8.0. This is new evidence for the
current implementation. Which earlier change first enabled the
construction remains open. See the
[measurements](../bench/history/2026_12_20_cubical_rezk_construction/README.md).
