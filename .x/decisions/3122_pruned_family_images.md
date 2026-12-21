# 3122. Solve a newly pruned family at a shared image

A reflexivity pattern may need the pruned family before postponed
equations run again. In `?F B g (g i) = B (g i)`, the fresh index
is unavailable in the solution. Pass the whole shared application
through the final parameter of the new head. Require two distinct
captured variables, an identical rigid application or first projection,
a newer index, and a fresh head from the same pruning operation.
Keep the original equation for the regular comparison. Test scope,
frozen and retained metas, mismatches, and rollback.

Can a consumer recover a family that was already pruned when the
equation arrived? See the
[measurements](../bench/history/2026_12_21_pruned_family_images/README.md).
