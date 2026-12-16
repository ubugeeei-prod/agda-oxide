# Infer endpoints before opening a copattern argument

The checker ran out of depth in the first isomorphism of
`RezkByHIT.RezkHomSet`. In a diagnostic build the inferred object
of composition inside the inverse field referred to the same inverse
through a metavariable. Reading its solution kept applying that field.
Writing both endpoints of `TypeOfHLevel≡` explicitly removed the cycle.

In [application planning](../../agda-oxide/semantics/elab/expressions/head_application.ml),
consider an explicit final argument `x` with result `B x`. Checking a
waiting function can solve `B` to a constant lambda. When a clause is
present in the final argument and the expected type is a path, first
check the waiting function. Read the solved family under a 256-node
limit. An unknown read mask, a tactic or a reference to the argument
prevents the early comparison. Limit this operation to lossy inference
outside operand capture and rewriting.

Try equating the constant result with the expected path. The existing
trial rolls back a mismatch or new postponed equation. Always check the
written argument and compare the actual application result as before.
The [Agda specification](../../agda-oxide/semantics/elab/expressions/head_application.agda)
distinguishes independence of the type from the value returned by
application. The [native cases](../../agda-oxide/semantics/elab/expressions/head_application_test.ml)
also reject an inverse pointing the wrong way and an omitted inverse.

The [measurements](../bench/history/2026_12_16_constant_path_families/README.md)
cover two reduced isomorphism fields and the complete module.
The latter still stops in `RezkId`. Can the evaluator expose the
diagonal transport through its square of universes?
