# Distinguish argument order inside a retained lambda

The call to `Terminal⇒End` in the last proof of
`Categories.Diagram.End.Parameterized` compares a bound variable with a
solved meta applied to its context. Reading the selected index alone would
give a wrong answer when two arguments have traded places.

Exercise both projections with the same two lambda arguments, once in
each order. Require the call shortcut to decline the wrong variable and
the switched application. Roll back each solution and check the same
calls again before choosing the other projection.

The native unification suite passes 459 cases, including these checks in
all four evaluators. Whether a bounded comparison can avoid the repeated
unfolding in the package remains open.
