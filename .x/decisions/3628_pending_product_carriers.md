# Inspect a product over a pending carrier

A polymorphic proof passed to a macro can bind a variable whose
carrier is still a metavariable. Reuse the universe on the matching
obligation when the original environment and the complete application
match. Keep the existing check for a family applied to an index.
Neither path solves the metavariable. The product's domain and result
remain opaque in their respective scopes.

Agda 2.8.0 with double checking and all four release modes accepted a
polymorphic variable and a closed proof at the requested carrier.
They rejected the wrong head and a proof of `x ≡ x` at `x ≡ 0`.
The regression also rejects a result used outside its binder.

A diagnostic replay now passes `compute-args′` and reaches
`getContext` at 52:13 in Equality's parametrised tests. Can that
operation expose the module telescope in declaration order? There
is no coverage credit. The propositional module checks 236 definitions.

The native check passed 8,815 tests and 476 safe specifications.
The final diagnostic wording in the test also passed the incremental
check. Both CPU comparisons were slower. The larger difference for
Function-universe fell from 9.4% to 0.7% on repeat, with less than
0.1% change in retired instructions on that module.

See the [control measurements](../bench/history/2026_12_23_pending_product_carriers/README.md).
