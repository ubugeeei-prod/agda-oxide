# Keep expensive erasure visits across runs of leaves

Checking Equality's Modality.Identity used the entire checking
budget inside the imported Modality.Basics even though the same
source passed on its own. A single inferred solution accounted
for over fifteen million visits before the check stopped.

In the [long walk table](3315_long_erasure_walks.md), split
each group of sixteen slots into two queues of eight. One
holds visits with at least 128 descendants. Reserve the other
for smaller visits so that leaves cannot displace all the large
subgraphs. Probe both queues with the same identity, context,
position and expected type checks. The table still has 8192
slots. The threshold changes retention only. Hits still cost
a step and check depth. The single-slot path is unchanged.

In exploratory runs, doubling the probe width alone allowed
the import but the expensive visit still took about 2.96 million
visits. The split brought it down to about 1.72 million visits
on both the direct and importing paths. A longer hash prefix
also helped on its own but exhausted the budget earlier when
combined with wider probes. Keep the shorter bounded hash.
The existing alternating-pair tests cover acceptance and rejection
of an erased final argument. Bag-equivalence still exhausts its
budget in a separate check.

See the [control measurements](../bench/history/2026_12_21_costly_erasure_visits/README.md).
