# Keep the levels of a function type under local binders

A Pi records the levels of its domain and codomain, so that transport along
it can be computed. A level that is still waiting for its type obligation
was kept only when it was applied to the whole current context. A level
created before a lambda is applied to the part of the context that precedes
the lambda's binders, so the evidence was dropped.

`CommAlgebra.Univalence` of Cubical f92da774 has such a type at 42:25, in
`λ X → ⟨ R ⟩ → ⟨ X ⟩`. Transport along it stayed stuck and the two sides of
the equation could not agree.

Also accept the identity on a prefix of the context. The level then still
does not mention the argument of the Pi.

The small test is rejected without this change. With
[decision 3784](3784_records_from_target.md), the helper `computeSubst`
passes. The module still exhausts its budget where it uses that helper, at
33:14.
