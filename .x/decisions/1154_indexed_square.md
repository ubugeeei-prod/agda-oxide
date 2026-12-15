# Keep successor indices fixed while opening a square

At f92da774 the path `incl∷` in Cubical.HITs.James.Inductive.Base
targets `𝕁ames (suc (suc n))`. Both occurrences of successor are
fixed before the interval opens. The declaration of `coh` also needs
a moving side `incl (unit xs i)` opposite the fixed point
`x₀ ∷ incl xs`.

## Inspect the target and the sides

In [datatypes.ml](../../agda-oxide/semantics/elab/datatypes/datatypes.ml) follow
a unary builtin successor spine to a bare field in the constructor
telescope. Stop the field range before the first interval and charge
each step. This only determines whether the index is fixed. Index
unification still sees the complete original index, so an extra
successor on the right-hand side of a clause is observable.

For a square, allow one earlier line at the first coordinate under
one saturated point of this datatype. Require a fixed saturated point
on the opposite side. Sibling arguments may be fixed fields, earlier
parameters or their projections, or one further point with fixed
arguments. The same successor test applies to fields in these fixed
arguments. The ordinary signature check still compares the corners,
the outer boundaries must still be earlier constructors, and the
inner edge family must be independent of the first coordinate.
The existing face checks run with the other coordinate generic.

[SquareEdges.Raised](../../agda-oxide/semantics/elab/datatypes/datatypes.agda)
models the side in the twice-raised fibre and proves that the corner
equations suffice for the two inner face equations. It also exhibits
a line for which freezing the moving side at its first endpoint
would be inconsistent. This proof assumes typed edges and their
endpoint laws. The [executable controls](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
exercise the actual classifier, index comparison and face checks.

See [the oracle and cost comparison](../bench/history/2026_12_14_indexed_square/README.md)
for the deliberately unsupported cases.
