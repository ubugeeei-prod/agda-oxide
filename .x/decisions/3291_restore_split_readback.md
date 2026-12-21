# Restore ordinary readback for top-level splits

Revert the implementation and test change in [3290](3290_top_level_split_targets.md).
The focused suites passed but the full check at 7589dad6d failed the
forwarded record projection reflection case and the opaque clause HIR
snapshot. A completed name is observable in both paths. Keep both
expectations intact. Can the optimization be confined to an expensive
subterm without changing the ordinary target seen by reflection?
