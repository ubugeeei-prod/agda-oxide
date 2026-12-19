# 2814. Bound copying under open pair families

In Cubical Mini's natural order proofs the result of an overloaded application
can be `?B (f , x)`. Copying this into another solution before instance search
chooses the family expands an inverse equivalence. A diagnostic run saw over
500,000 renaming visits in one assignment in the multiplication proof.
The last exponentiation proof also copies a large argument through a sparse
inverse. A subsequent check for open metas then evaluated over five million
nodes while the store size stayed fixed.

Allow 8,192 node visits for this speculative copy in either inverse. Count
repeated visits to shared arguments because the installed syntax can later be
evaluated repeatedly. Charge a step for each block of 64 visits. Let a private
stop escape ordinary scope recovery and ask the caller to retry the equation.
The family may then discard the argument. No partial term is installed.
Keep normal resource exhaustion distinct. Frozen heads, operand capture and
rewriting retain their ordinary behavior.

Deferring every such equation broke instance inference in
`Foundations.Univalence`. Bounding only the identity substitution left the
last proof expanding. The regression exercises small, large, escaping and
cyclic arguments and retries after a constant solution. The cap can leave an
equation unresolved when the head never becomes known independently.
See the [package measurements](../bench/history/2026_12_20_cubical_mini_natural_order/README.md).
