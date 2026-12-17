# Select the endpoint of a path defined by interval clauses

Cubical.Algebra.Polynomials.UnivariateList.Base defines `Poly→Fun (drop0 i)`
as `lemma i`. The where-function `lemma` has a path type, and its clauses
bind the coordinate before they match on a natural number. Applying the
path at an interior coordinate runs the function directly, so the value
no longer carries the endpoints of the type. The boundary check of
`polyEq (drop0 i) (drop0 j)` later substitutes `i0` for that coordinate.
`lemma … i0 n` then stayed stuck on `n` and was compared against the
endpoint function, and the module failed at 184:5.

Upstream reduces such a call by its interval pattern ([`reduceIApply`]):
an argument that is `i0` or `i1` in the position of a path coordinate
selects that endpoint of the type, whatever the clauses wait for.
The evaluator now applies the same rule to a call that its case tree
leaves stuck. It walks the type of the definition with the arguments
of the call. Where the type is a path type instead of a function type,
an endpoint argument returns the corresponding endpoint applied to the
remaining arguments. The clauses have been checked against both endpoints,
so a call that already reduces keeps its result.

The rule reads the type only when some argument already is an
endpoint constant. The scan of the arguments does not allocate.
See the [measurements](../bench/history/2026_12_17_interval_clause_endpoints/README.md).

Agda 2.8.0 accepts the reduced example in
`elab_constructor_and_face_test.ml`, and rejects the variant that reads
the other endpoint. The module checks 92 definitions with the change.
Its dependent UnivariateList.Properties next fails at 79:3, which
matches on a higher inductive type in an unsupported form.

[`reduceIApply`]: https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Reduce.hs

## Re-entrancy

Reading the type evaluates its codomains, and that evaluation can meet
other stuck calls at endpoints, including calls of the same definition.
Cubical.HITs.Join.Properties then recursed until the depth budget was
exhausted. A flag in the evaluation scope now keeps calls stuck while a
type is being read for an endpoint.
