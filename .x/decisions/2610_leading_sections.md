# Let a later operand determine a leading section

In `pure (_$ v) <*> u`, the action instance for the section depends on
the function type inside u. The expected argument of pure can still
be a metavariable, especially when the effect is a record projection.
Waiting only for the domain of an already visible function works for
the plain version but fails for the projected version.

In cubical mode postpone a leading section when either the entire
expected type or its explicit domain is flexible. Keep the existing
entry condition for trailing sections. On retry, allow the entire type
to remain pending. Forced replay still checks the section directly,
including instance resolution and the written operand.

Agda 2.8.0 and the new test agree on a projected effect applied to
natural numbers. Both reject a Boolean in place of zero. The previous
checker stopped at a blocked action type. The
[release comparisons](../bench/history/2026_12_19_leading_sections/README.md)
cover the original interchange law and dependent imports. The
composition constraint in Meta.Effect.Bind.Lawful remains open.
