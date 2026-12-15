# Read mixfix patterns before deciding whether to wait

A clause like `λ where [ p ] → p` has three atoms but only one
pattern. Treating the initial bracket as a variable caused the checker
to split on an unknown type in Text.Regex.Properties at 69:42. In this
case the overloaded constructor depends on the result of the surrounding
application, which has yet to be checked.

When the function type, domain or result is still open, resolve multi-atom
clauses using the same pattern grammar as the auxiliary function that
will check the lambda. Skip hidden arguments when locating the first
explicit pattern. Keep the direct path for a single atom and the normal
final check for unresolved constraints.

Both Agda 2.8.0 with double checking and agx accept the reduced example in
[expression_test.ml](../../agda-oxide/semantics/elab/expressions/expression_test.ml).
Changing the body to `Set` produces a type mismatch at the body in both
checkers. All six roots that previously stopped at this split now check.
Pin the 93 definitions in Text.Regex.Properties as a conformance case.
See the [timing control](../bench/README.md#mixfix-lambda-domains).
