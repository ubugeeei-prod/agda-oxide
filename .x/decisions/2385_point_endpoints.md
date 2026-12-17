# Finish an earlier point clause at a path endpoint

After [section inference](2384_path_sections.md) the free abelian group
example reaches the clause `Free→ℤFin n (identityᵣ a i) = Free→ℤFin n a`.
The point case for multiplication has one more argument. When the
endpoint is computed that argument is still missing. Applying the
result later sees the unfinished owner as opaque.

Keep the direct and typed comparisons first. If the latter fails,
restore its assignments before retrying. At a relevant function type,
apply both sides to the same fresh variable. An explicit argument from
the path clause already supplies this variable in the other case.

Only replay a blocked call to this owner with the same rigid prefix,
a point from the current split, the declared field count and a trailing
argument. Use the earlier checked tree, including its bound aliases.
For `f (pair a unit) n`, a result such as `plus (f a n) (f unit n)`
can still be blocked on the unit. Allow this same step on the immediate
operands only. The owner remains opaque throughout. No recursive
unfolding rule is installed. The ordinary termination analysis still
sees the original clauses. Skip replay under seals, capture or rewriting.

Agda 2.8.0 and the four evaluator modes agree on eleven probes with
builtin naturals and eleven with local naturals. Both endpoint orders,
an explicit binder, a lambda and a parameterized function are covered.
Changing a parameter, the point or the unit law is rejected. The
[model](../../agda-oxide/semantics/elab/clauses/point_endpoints.agda)
proves the resumed equation for a small point algebra. It does not
verify substitution or the compiled case tree.

[Control samples and resource boundaries](../bench/history/2026_12_17_point_endpoints/README.md)
record the comparison.
