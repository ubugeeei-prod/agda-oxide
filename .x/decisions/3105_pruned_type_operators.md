# 3105. Recover projected bounds under a pruned type operator

A subtype predicate can end in a postulated type operator applied
to a level, an index and the carrier. The index may itself be a
projection of a sealed pair. Inspect its public telescope for up to
eight relevant arguments and verify the actual projection in the
completed eta record. Reuse the existing bounded inverse traversal
in lossy inference. Keep ordinary scope checks, rollback and the
strict path unchanged. Can the remaining composition be checked
by comparing the original operands of both relations? See the
[measurements](../bench/history/2026_12_21_pruned_type_operators/README.md).
