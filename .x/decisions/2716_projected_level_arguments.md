# 2716. Flat maxima as arguments to projected levels

A level such as `M .adj (a ⊔ b)` can occur twice after solving
metavariables. Compare each argument's constant and both inclusions
of its shifted variables. Limit each inner maximum to eight atoms
and charge every comparison. Preserve the outer limits, projection
and receiver checks and the restrictions on rewriting and capture.

The tests vary order, offset, constant and membership in both
directions. Nested functions and unresolved operands still use
the ordinary constraints. The [package case](../bench/history/2026_12_19_cubical_mini_idiom_compose/README.md)
previously stopped at line 80 of the composition law.
