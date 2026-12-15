# 1072. Meet successor bounds and prune an inaccessible variable

For agda-unimath's truncations the solver sees both
`?m Γ ⊔ lsuc l = lsuc l` and `?m Γ ⊔ lsuc l = ?m Γ`.
The two inequalities imply equality by antisymmetry. Either alone
is insufficient. Extend the existing reciprocal level check to a
single successor of a rigid variable. Preserve the offset and the
whole argument spine, check that the variable is in scope, and
ignore guarded equations. Use the same 32-equation search limit.
The [specification](../../agda-oxide/semantics/core/unify/unify.agda)
includes a computation under one additional binder. Native tests
cover rollback, guarded equations, permutations and missing slots.

In TypeTopology's UF.Size, an equation of the form
`?F Γ (f Γ z) = ?A Γ` can arise before the clauses for z have been
checked. If ordinary assignment fails, use the existing scope pruning
when f is a clause function blocked on the fresh variable z. Require
the same full variable context in both unknowns and the application,
a relevant final argument, no rewriting and an unfrozen, disposable
meta. Leave the equation pending for ordinary retry. A known Boolean
alone supplies no evidence to discard a parameter. A separate negative
test keeps its universe unsolved.

These fix reduced examples and the first failing step in a prefix of
truncations. Both full modules hit a resource limit in the combined
build. Keep the default budgets and exclude those files from successes.
See [verification](../bench/history/2026_12_13_index_transport/README.md).
