# Check the four faces of a set-truncation branch

In Cubical's `HITs/SetTruncation/Properties.agda`, the recursor matches
`squash₂ x y p q i j`. Fixing `i` requires the owner applied to `p j` or
`q j` for arbitrary `j`. Fixing `j` requires the owner applied to `x` or
`y` for arbitrary `i`. The paths have the same endpoints, so both ways
of restricting to a corner agree.

[SquareSplit](../../agda-oxide/semantics/elab/clauses/clauses.agda) models
endpoints and named neutral positions. It proves that the four checks
are equivalent to preservation of the owner call on every face.
`Calls.face-call` uses the [exposed slot selection](0886_nested_owner_arguments.md)
to recover that call after substituting the boundary argument.
`Recursor` verifies the shape used by the recursor, filling between the
images of both paths, independently of the interior values.

`CornersOnly` exhibits two paths from zero to one taking different
values at a neutral position. With the identity owner, always returning
`q j` passes all corner checks and fails on the first face at that
position. Keeping the other coordinate generic detects this error.

Agda 2.8.0 with double checking and agx checked the safe specification.
It assumes the path endpoint equalities and models a fixed result type.
It does not establish dependent elimination, termination or correctness
of the executable clause compiler.
