# Reuse equality of the arguments of a partial application

The Cubical `Foundations.Cubes.Subtypes` check at `938314be` spent much
of its time comparing nested applications. A macOS sample showed
`Unify.same_spine` recursively comparing the same arguments in a
successful comparison. For two partial applications of the same
function, the [eta rule](0551_partial_applications_by_eta.md) first
tries `unify_spine` with solving disabled. A success used to fall
through to `unify_spine` again. With solving already disabled this
repeated the same work twice per level.

Return on that success when solving is disabled. A solving comparison
must still visit the arguments to
[reuse erased evidence](0253_reuse_checked_irrelevant_evidence.md).
If the arguments disagree, compare the applications at a fresh variable
as before. Only functions with a body take this branch, so primitive
path and Glue rules are unchanged. No equality is cached across calls.

The native tests require one comparison step for each of 32 nested
applications over a shared leaf. A limit of 31 steps or depth 31
still stops the comparison. Other controls test both outcomes after
eta expansion and show that only solving mode assigns an irrelevant
argument. The [paired checks and budget measurements](../bench/history/2026_12_12_partial_comparisons/README.md)
include Agda examples and a rejected implicit argument.

Read-only comparison now walks this chain once. Solving mode can still
revisit prefixes quadratically. Avoiding those visits would require
knowing when no assignments are possible.
