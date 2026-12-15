# Restrict implicit arguments inside neutral arithmetic

In Cubical.Data.Nat.Order at f92da774, the composition at line 162
requires solving `?b m = m * suc (?k m i)`. The local argument i
belongs only to the second telescope. Multiplication stuck on a bare
variable cannot take the two-literal fast path, and suc retains its
argument. Drop i from the inner metavariable and retry the original
equation. The enclosing sum then determines k. This does not assume
multiplication is injective.

Extend [scope restriction](0860_rigid_argument_scopes.md) through
non-record constructors and rigidly blocked binary Nat addition and
multiplication with a bare variable on the left. Skip rewrite heads,
projections and pending matches. Keep the guards on frozen goals and
nonlinear spines. The restriction creates a fresh goal, so a missing
constraint still fails.

Agda 2.8.0 with double checking and agx accept ProductScope in
[unify.agda](../../agda-oxide/semantics/core/unify/unify.agda), including the
reflexive comparison with explicit arguments. Both reject the variant
where take returns a plain natural and has no prefix argument, leaving
the factor undetermined. The native test covers a flexible prefix and
attempts to escape the scope after it becomes rigid. The unchanged
Nat.Order source now passes with 189 definitions.

[Equal-output measurements](../bench/history/2026_12_12_product_scope/README.md)
