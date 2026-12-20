# 2892. Preserve open families during structure comparisons

The transport change in [2891](2891_computed_transport.md) restored the
permutation example but replaying Ordinal exhausted the budget in
Woset.Simulation at 693:32. An expensive lambda or populated constructor
can still represent a structure applied to a variable. Quoting its
expanded image loses the small application needed for comparison.

Keep the same result sharing, cost and spine bounds. Retain the original
application for these two shapes inside a line comparison and when the
first argument is rigid. Restricting this to line comparisons alone
still exhausted Simulation. Ordinary closed lambdas remain directly
available and primitive transport remains exposed. The evaluator test
checks sharing of a closed result and both open cases in all modes.

Can the consumer request the application only when it inspects the
free variables of the image? See the
[measurements](../bench/history/2026_12_20_cubical_open_families/README.md).
