# 3172. Stop checking emptiness at the first possible constructor

An emptiness query needs to exclude every constructor to report
an impossible case. A single possible or undecided constructor
suffices to stop. Visit constructors in declaration order with the
same telescope and index checks. Keep the full array of outcomes
for callers that build a split. Exercise the final possible and
undecided constructors, an entirely excluded family and the
resource boundary.

How much of the remaining cost comes from repeated queries for
the same telescope? See the
[measurements](../bench/history/2026_12_21_indexed_emptiness/README.md).
