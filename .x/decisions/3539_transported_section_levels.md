# Retry solved section levels before comparing transported functions

In a transported section the family argument can determine a universe
under a lambda. When the second level has since been solved, opening
two distinct function aliases may copy the outstanding equation many
times before the next ordinary retry. In a diagnostic run of
`Ordinals.Exponentiation.Paper`, the comparison in Theorem-20 exhausted
the remaining 99,113,932 steps and added 1,255,617 postponed equations.
Retrying the original 36 equations first discharged them in 349 steps.

Before subtyping a function call in lossy mode, retry at most 64 pending
equations when the leading unguarded equation relates the expected
family level to a solved level at the same offset. Require a solved
section argument and skip frozen levels, speculative assignments,
operand capture, face constraints and rewriting. Use ordinary equation
replay and still check the full subtype relation. The bound limits
which queues qualify, without dropping any obligations.

Agda 2.8.0 accepted the reduced transport and rejected a witness at a
different product. In all four evaluators the successful example moved
from a minimum of 3,336 steps to 2,236. The regression uses 2,800 and
checks that the wrong witness produces a typing error. The release
checker also finished the 804 definitions of the pinned paper in all
four modes with the default kernel budget.

See the [control measurements](../bench/history/2026_12_22_transported_section_levels/README.md).
