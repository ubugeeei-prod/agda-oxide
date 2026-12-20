# 3006. Check a projected function at its complete hidden type

A constructor selected by its expected type can receive a projected
function whose complete implicit telescope is already known. Recognize
a local projection by the checked tree of its unsealed binding. Require
two explicit operands, multiple constructor candidates, record eta
and a bare projected name. Resolve the name with the usual relevance
and erasure checks. Keep it whole only after conversion of its full
type to the expected hidden function type. Otherwise use ordinary
operand checking.

Reordering hidden arguments and explicit result annotations on
unambiguous constructors can still leave unsolved arguments. How
should the checker infer those without propagating a result too early? See the
[measurements](../bench/history/2026_12_21_hidden_projection_field/README.md).
