# Separate universe ordering and unification trials

The level-order module owns inequalities, sort ordering, and level
defaulting. It takes the existing conversion and equation operations
from Unify. The transaction module owns trial and exception rollback.
Both callbacks can borrow local state, and failure restores assignments
and postponed equations while leaving consumed work charged.

The Unify entry points preserve their names and modes with explicit
forwarding functions. All 252 native unification cases pass. Agda 2.8.0
and all four Ag2O evaluator modes accept the level-order and trial
specifications.

The [paired measurements](../bench/history/2026_12_15_unify_level_order_and_trials/README.md)
preserve the output of the 183-definition level specification and the
native test suite. Both measured CPU-time intervals include zero.
