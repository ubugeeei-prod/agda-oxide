# Wait for section domains in dependent pairs

In Cubical Mini's Foundations.HLevel.Closure at line 174 the first
component of a retract is a trailing operator section. Its argument
type can depend on the second component. Candidate collection checks
local variables for instance fields and must wait on an open domain.

Extend [pointwise section checking](2495_pointwise_sections.md) to
other result types. The obstacle is the argument type. Keep the
guard on cubical mode, explicit binders and trailing sections at
insertion and retain the domain check on retry. Forced checking still
requires evidence and a well-typed operand.

Agda 2.8.0 and the checker accept an action whose domain is given
by the second component and reject replacing the Boolean with zero.
All 152 expression cases and 126 instance cases passed. The original
file now stops at 233:72 with an unresolved H-Level instance.
See the [controls](../bench/history/2026_12_19_pair_sections/README.md).
