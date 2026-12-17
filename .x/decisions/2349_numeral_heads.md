# 2349. Keep a constructor returned by numeral conversion

In Cubical.ZCohomology.Groups.Unit, the equation comparing the base
points of two reduced cohomology groups needs the omitted index of
`0ₕ∙ _`. The zero clause of `coHom-pt` returns an integer. Its numeral
method yields the constructor `pos`, but clause inversion retained only
literal results of such methods.

Use the constructor head of the value already computed by the guarded
numeral projection. Leave the existing ambiguity, eta, rewrite and
inversion checks in control. In particular, do not unfold arbitrary
applications during head discovery. An experiment expanding a family
through a wrapper and a natural number split solved an index which
Agda left open.

The regression failed with an unsolved metavariable before this change.
Agda 2.8.0 and all four evaluator modes agree on nine examples, including
a conversion with a different constructor, two clauses matching the
same constructor, a missing instance, a wrong index and the wrapped
family. The focused suites passed 3,126 named cases.

[Measurements and root checks](../bench/history/2026_12_17_cubical_numeral_heads/README.md)
