# Retry equations between distinct metavariables after narrowing

The law in [the generalization test](../../agda-oxide/semantics/elab/constraints/generalization_test.ml)
compares two ways to apply congruence to a composition. Its type mentions
generalized maps `f` and `g`. Each starts with a dependent codomain.
In the left-to-right formulation the first comparison needs to reconcile
the codomain of `g` at a fresh variable with the domain of `f x`.

Agda 2.8.0 on the reduced example with `-v tc.meta.assign:30 -v tc.meta.kill:30`
compares `_B_119 Γ x` with `_g.P_98 Γ x₁`, removes the argument `x₁`
and solves both through a type over `Γ`. A later occurrence of `g`
can then use that same type. Deferring the comparison after narrowing
lets a later argument choose `g.P u` before the earlier comparison has
established independence from the argument.

In [Unify](../../agda-oxide/semantics/core/unify/unify.ml), first try both
ordinary assignment directions. When both fail on distinct writable
heads applied to lists of distinct bare variables, a common solution
can only refer to variables in both lists. Drop the other arguments of
ordinary holes. Retain the original binder order on each side. Never
prune a generalized head here. Retry the original comparison immediately
after a successful restriction, so normal assignment still checks the
scope and occurrence conditions. Every retry follows a strict decrease
in the number of arguments of at least one ordinary hole. Spine scans
and membership tests consume the existing work budget.

Skip restriction for frozen heads, preserved scopes, operand capture
and active rewriting. A repeated variable, projection or computed
argument also prevents this intersection. Keep the same-head case
separate. For example, `h a ≡ h x` by itself leaves a constraint on
the inherited family of `h`. Forcing it to be constant would accept
programs that Agda rejects, even inside an unrelated composition law.

[The control and differential checks](../bench/history/2026_12_14_distinct_heads/README.md)
record the diagnostic change for transitivity and outstanding differences.
