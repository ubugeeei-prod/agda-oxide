# Keep recent completed pairs in the captured graph comparison

The [structural capture comparison](1037_dependent_carriers.md) checks
immutable value graphs before opening two copies of identical lambda code.
Its hash finds a bucket. A hit requires both physical identities in order.
Fresh copies of the same structure have the same hash but different
identities. The original policy kept the first 16 pairs indefinitely,
so later comparisons could no longer record a shared subtree. Repeating
that subtree could consume the entire local 65,536-step probe budget.

In an isolated diagnostic build, 63 of 65 sampled steps in the large
comparison for `uaGroupId` in Cubical's GroupPath were inside
`matching_captures`. The samples recorded the stack on a tick when the
remaining counter was a multiple of 1,048,576. Bulk charges can skip
samples. This locates work without assigning an exact fraction of time.

Prepend each admitted pair and keep the 15 most recent predecessors.
For a full bucket this copies 15 list cells. Restarting the bucket with
a single pair had similar instruction counts and slightly higher median
CPU time and peak RSS. Keep the other useful pairs available.
Read the bucket again after descent, since children can publish evidence
in the same bucket. Admit only a completed, equal pair with at least
eight child steps. Keep 2,048 buckets, 16 pairs per bucket, the existing
depth and probe limits, the same per-edge charges, and the same scope
cleanup. Eviction removes evidence only. A miss still compares the graph
or falls back to ordinary unification. The checker consumes no solution
state to establish these structural identities.

The regression fills a bucket with fresh copies, checks that a subsequent
pair is reusable in two steps and rejects a changed leaf. The
[measurements](../bench/history/2026_12_14_capture_eviction/README.md)
compare identical checked outputs and include the remaining limit on
the full upstream source.
