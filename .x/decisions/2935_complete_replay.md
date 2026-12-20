# 2935. Replay the complete packages after the retained-call changes

After the regression in the termination scan described by decision
2918, replay all complete projects on a single build. Compare both the
file counts and the ordered output digests. Reuse the same membership,
pins and limits. All 16 matched. The other 36 projects remain partial
and this replay does not change any cumulative counts.

Which later changes affect the cost of these full replays? See the
[measurements](../bench/history/2026_12_21_complete_replay/README.md).
