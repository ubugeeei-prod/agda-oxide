# 3102. Inspect completed calls and bound readback of map pairs

An equivalence in Fin/UniverseInvariance exposes two applied maps.
After solving, allow inspection of completed calls with retained
arguments when comparing copies is safe. Inspection cannot assign
metavariables. In the pending check for a local map pair, keep the
parent when a bounded readback cannot settle its dependencies.
The scan charges the original budget. Regression cases cover
unfinished declarations, failed comparisons and rollback across
all four evaluators.

Can the same conservative rule help other pairs without increasing
the cost of ordinary completed comparisons? See the
[measurements](../bench/history/2026_12_21_completed_map_pairs/README.md).
