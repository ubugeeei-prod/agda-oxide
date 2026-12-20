# 2938. Restrict dependent pair fields under a rigid match

A rigid split can retain a dependent pair in a blocked application. When
its first field is in scope and the second is flexible, an extra local in
the second field can prevent solving the surrounding equation. Restrict the
field's arguments before retrying the ordinary assignment and conversion.

Require a visible, relevant unary call returning a datatype and a relevant
two-field eta record without indices. Exclude rewriting and operand capture.
The solver still checks scope and occurs conditions. Cover the positive
case and non-eta, erased, irrelevant, frozen, blocked and escaping cases in
the unifier tests. The companion Agda example checks the dependent case.
Lint and 1,432 named cases passed.

Schmitty still has imports requiring different options or unavailable
modules. Which remaining roots can run unchanged on the pinned libraries? See the
[measurements](../bench/history/2026_12_21_rigid_pair_fields/README.md).
