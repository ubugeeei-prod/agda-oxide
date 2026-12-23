# Reuse shorter rigid comparisons in dependent pairs

The [field witness](3689_rigid_field_checks.md) left a repeated
comparison just below its admission threshold. In Circle.Induction
two different obligations each check a second field headed by
transport. A diagnostic traversal charged 14,277 steps per comparison.
The whole adoption of a parent repeatedly cost 14,973 steps even
when forcing its solution cost just one.

Admit a successful rigid comparison from 8,192 steps. This changes
which result can occupy the existing slot. It does not increase its
capacity or change the lifetime, invalidation rules or checker budget.
The four-mode test covers both sides of the new boundary and still
exercises failure, incomplete heads and rollback.

The focused suite passed 204 metas cases and a level differential.
The incremental check passed 8,836 tests and 477 specifications.
All four evaluators accepted agda-unimath's subfinite-indexing.
In a one-job reference replay with `OCAMLRUNPARAM=o=25` the release
still exhausted the default budget at 345:31 (147.43 user seconds,
1,472,872,448 bytes peak RSS). No inventory change. Can dependency
checking settle the parent before the next declaration?

See the [control measurements](../bench/history/2026_12_23_rigid_comparison_cost/README.md).
