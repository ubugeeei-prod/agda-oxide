# 3234. Share a projected head across refined pairs

On creating a typed metavariable, pass the remaining projection
of a binary eta record if the exact copied head already occurs
as a separate argument. Charge each step of the search. Require
the same owner for the free tail, an earlier source for the copy
and the record's actual relevant projections. Keep ordinary
arguments under rewriting, operand capture and reconstruction
of an existing metavariable.

This avoids asking inversion to assign a repeated variable.
Can the same rule account for the variant with erased types? See the
[measurements](../bench/history/2026_12_21_shared_pair_heads/README.md).
