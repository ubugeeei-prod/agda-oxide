# Split a homogeneous square inside a constructor field

At Cubical f92da774, the inverse map in
`Structures/Relational/Maybe.agda` matches `just (squash/ x y p q i j)`.
The earlier checker allowed this square as a direct argument but stopped
at the first quotient pattern when the argument was wrapped in `just`.

In [indices.ml](../../agda-oxide/semantics/elab/constraints/indices.ml), admit a
nested square only on this additional condition. The datatype has no
indices, the second coordinate reaches the datatype immediately, and
the two paths and both shared endpoints are bare fields introduced by
this split. Keep the existing restrictions on the surrounding constructor
and any earlier boundaries. Nested squares with computed sides and
additional coordinates remain outside this rule.

For each of the four faces, restrict one coordinate and leave the
other generic. The existing clause checker rebuilds the enclosing
constructor before selecting the function arguments. The
[field-call proof](../../agda-oxide/semantics/elab/clauses/clauses.agda)
shows that selecting those arguments passes the rebuilt value once
and skips the field and the additional split bindings. It assumes a
typed square and a fixed wrapping function.

Agda 2.8.0 with `--double-check` and the
[executable controls](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml)
accept the nested copy and its interior equation. Both reject each
of four face mutations, a missing square branch, a missing coordinate
and recursion on the original wrapped square. Two of the face
mutations produce an unsolved constraint in Ag2O and unequal terms
in Agda.

Agda 2.8.0 with the library flags checked the original Maybe, Macro,
Auto and MultiSet modules. Ag2O checked 31, 30, 35 and 109 definitions
respectively at the default limits. MultiSet, the copy example and
the specification also passed in reference, cached, native and
projection modes. The RepresentationIndependence paper module still
exhausted the default resource budget.
