# 3101. Restrict arguments under completed sealed families

When inferring the domain of a local lambda, a completed opaque
type former may block on its own hidden body. The visible telescope
can still establish that all arguments are relevant. Follow at most
32 applications ending in a universe and charge each inspection.
Require the completed declaration, its own blocker and a sealed
function without clauses or a builtin in the visible signature.

Keep partial applications, erased or irrelevant binders, rewriting
and operand capture on the old path. This restricts the domain of
a metavariable through the existing trial. Failed comparisons must
still restore all assignments. Can any other blocked signatures meet
the same conditions without relying on an implementation body? See the
[measurements](../bench/history/2026_12_21_sealed_family_arguments/README.md).
