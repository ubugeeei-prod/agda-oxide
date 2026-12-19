# Reflect arithmetic goals in dependent pairs

The [pair goal change](../../../decisions/2810_arithmetic_pair_goals.md) moved Cubical Mini's
Data.Nat.Order.Base from line 94 through the solver at line 111.
Instance search at line 232 remains open. No path is added here.

The [ABBA ABBA control](controls.tsv) checked Data.Nat.Solver in
fresh one-job reference processes. Both builds reported 79 definitions.
Mean user CPU was 3.60 s before (3add217a2 code) and 3.56 s after.
Peak RSS was 191,627,264 and 190,169,088 bytes during concurrent work.

Separately, a reference replay of the [first 505 paths](../2026_12_19_cubical_mini_lower_sets/current.txt)
under the Cubical Mini root matched all paths and definition counts.
It used release code through 915c2e897 in fresh batches of at most
25, with one job, compact diagnostics and default limits.
