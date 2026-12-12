# Check homogeneous square constructors on field boundaries

Cubical v0.9 defines the last constructor of its set quotient as an
equality between two paths. Agda 2.8.0 accepts the declaration. At
`0fd54d9f` the first interval application still returned a path, so
agx rejected the constructor at `Cubical/HITs/SetQuotients/Base.agda:16`.

In full cubical mode, allow an unindexed constructor returning
`p ≡ q` for fields `p q : x ≡ y` with field endpoints `x` and `y`.
Require independence of the first interval, and open the second path
at a fresh point before checking the datatype and every parameter.
The field restriction keeps hidden endpoint expressions out of the
inner path. Existing path application computes all four boundaries.
Splitting such a datatype is still unsupported. A one-dimensional
branch would check only two faces. Higher dimensions remain open.

Checking the fields also requires the occurrence information that
Agda registers for the checked path builtin. Follow
`Agda.TypeChecking.Rules.Builtin.builtinPathPHook` in the pinned
Agda checkout. The level is unused, the family strictly positive,
and both endpoints mixed. Apply this only after checking the
postulate against the builtin type.

Both checkers accepted a polymorphic square and its four boundary
equations. Both rejected a wrong boundary, a changed parameter, a
foreign target, an omitted square branch, a branch missing an interval,
an inconsistent branch, a negative occurrence inside the family and
recursive occurrences at either endpoint. Agda accepts the separate
three-dimensional example that agx still refuses.

On the fourteen pinned roots previously stopped at this declaration,
the base module now checks four definitions in all four evaluator
modes. The other thirteen reached `Cubical/Foundations/Equiv/Properties.agda:195`
in the isolated build. [Equal-output control measurements](../bench/history/2026_12_12_square_constructors/README.md)
cover ordinary path declarations and direct splits.
