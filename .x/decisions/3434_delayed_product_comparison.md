# Delay a record comparison at an open universe join

TypeTopology's ordinal product repeated a pending level comparison
through its order and proof fields. After a solved metavariable exposed
a second application of the same operation, the comparison consumed
over 82 million remaining steps. Even a diagnostic run with 240 million
steps ran out. The pinned budget remains 100 million.

In lossy mode, after the ordinary call trial, check whether exposing a
solution produced two calls to the same completed definition returning
the same eta record constructor. Require their spines to agree under
the bounded argument check except for a level immediately before the
last two arguments. When it is i versus i ⊔ ?m, postpone the original
comparison until the level can be checked. Avoid decomposing a
potentially non-injective application into mandatory input equalities.
Keep ordinary comparison in trials, on faces, under rewriting and
during operand capture.

The regression covers both directions in all four modes. It checks
the identity of the queued operands, leaves the hole unsolved and
requires retry to reject a conflicting solution.

See the [control measurements](../bench/history/2026_12_21_delayed_product_comparison/README.md).
