# 2962. Reuse completed calls during one closed comparison

Inside one lossy inspection, two closed calls can require the same
long comparison after a solution. Remember up to eight ordered pairs
of physically identical inputs at level zero. Require a completed
comparison costing at least 1,024 steps with no argument reads,
retractions, new metas, solutions or changes to the pending queue.
Never share a result between inspectors. Replay requests stay with
the inspector that made the original comparison.

Charge each hit and recheck the context and available depth. Decline
rewriting, capture, face restrictions, line reads and flexible
scrutinees. Tests exercise invalidation, replay and resource limits.
Can the remaining rationals be checked with less retained memory? See the
[measurements](../bench/history/2026_12_21_closed_comparisons/README.md).
