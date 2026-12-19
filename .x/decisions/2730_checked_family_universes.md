# 2730. Use the inferred universe of a family body

When resolving a function-like instance on a pair, checking the
family solution can expose a body in Set (i ⊔ j ⊔ m) at an expected
Set m. A pending equality of that same maximum with i ⊔ j then fixes
the level m. This is the type information missing from the
[withdrawn approach](2729_preserve_open_level_joins.md).

Only try this during the finite universe check of an owned solution
without cumulativity. Require the same ordered variable arguments to m
and both distinct local levels in its scope. Inspect at most 32 pending
equations, charge each step, ignore guarded equations and use a
unification trial for the assignment. The ordinary type check follows.

The [specification](../../agda-oxide/semantics/elab/constraints/metas_universes.agda)
proves the consequence of the two equalities. The
[tests](../../agda-oxide/semantics/elab/constraints/metas_universes_test.ml)
exercise the checker on a function stored in a dependent pair. Agda
2.8.0 and the release accept the inferred pair universe, reject a
different result carrier and leave the two bare proofs unresolved.
The core tests keep the bare equations open in both orders.

See the [fresh measurements](../bench/history/2026_12_19_cubical_mini_family_universes/README.md).
