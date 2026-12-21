# 3353. Retain completed arguments when finding pruning variables

When a rigid application or a pair duplicates a proof, collect
its free variables before expanding completed calls. A retained
call may keep extra variables. Keep the existing narrowing and
conversion checks. Restrict the choice to matching rigid arguments
or a shared opaque blocker outside faces and endpoint reads.
Which other rigid arguments lead to repeated expansion? See the
[measurements](../bench/history/2026_12_21_pruning_completed_arguments/README.md).
