# Restrict a binary family by its diagonal

At 915:113 of Equality's `Modality/Has-choice.agda`, the argument
to `ext⁻¹-refl` can depend on an enclosing variable. The checker
has both `F Γ x y = F Γ y y` and an equation fixing the diagonal.
The second spine repeats y, so the ordinary intersection of two
linear patterns leaves both equations pending.

Require one linear spine ending in the two freshest variables, and
the same prefix of distinct older variables on the other side.
Require bare variables throughout the repeated spine. The common
slots keep the prefix and y. Narrowing drops only x, and leaves the
new hole and the original equations for the ordinary solver. Keep
the frozen, retained and preserved scope checks. Do not use the new
case during operand capture or rewriting.

The adjacent Agda proof shows that the diagonal determines the
function under the given equation. It does not verify the OCaml
implementation. Native tests check both orders, the surviving
arguments and refusals for changed prefixes, repetitions, projections,
older inputs and protected holes.

Agda 2.8.0 with double checking and the four release evaluators agree
on two positive examples, two incorrect equalities and an undetermined
function. Has-choice progresses to 1411:86. What remains unknown in
the equivalence of a composition? No new coverage credit.

The workspace check passed 9,315 tests and 476 specifications.
Substitution used 6.0% and then 1.5% more user CPU. Function-universe
used 0.9% less and then 0.5% more. Mean instruction counts fell by
less than 0.2% on both controls.

See the [control measurements](../bench/history/2026_12_23_diagonal_intersection/README.md).
