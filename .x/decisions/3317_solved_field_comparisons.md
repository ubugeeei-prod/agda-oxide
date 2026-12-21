# Reuse completed field comparisons after a solve

Equality's Modality.Basics repeatedly compares a pair of fields
after an assignment in the same equation. Opening reuse ends at
that assignment. For ordinary unique inference, allow a subsequent
completed comparison of two binary constructors or two blocked
calls with the same head to serve matching copies.

Retain up to eight comparisons per equation. Match each input
against its own original graph without consulting solutions. Only
admit comparisons costing at least twice the probe budget, with
no solution, rollback, new meta, postponement or argument read.
Check level, origin, inversion and remaining depth on each hit.
Keep the separate cubical and inspection policies.

Tests cover ordered graphs, differing blockers, argument reads,
thresholds, mismatches, local depth and assignment invalidation.
With the same default limits the pinned reference check now reaches
the incomplete opaque signature at line 5259. No package path is
recorded for a partial check.

See the [control measurements](../bench/history/2026_12_21_solved_field_comparisons/README.md).
