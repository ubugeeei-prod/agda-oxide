# Refine enclosing evidence in separate with branches

In a local function with several branches, an enclosing proof may
be used only in the negative branch. The old collector considered
a single branch and discarded the whole list otherwise. This left
the flat order in Graded Type Theory's `Nat-plus-infinity` stuck
on the original equality decision.

Collect enclosing arguments from the plain bodies of all branches
before building the helper. Keep the global call and scope checks.
The existing abstraction deduplicates slots, replaces the scrutinee
in affected types and checks the resulting helper. Branches with
their own local declarations retain their existing handling.

The regression uses separate proofs in the two alternatives, one
inside a nested call. Agda 2.8.0 with double checking and the release
checker accept both correct uses and reject each wrong index.
All 43 abstraction cases and the dependent with differential passed.
The pinned file now checks 2,759 definitions in all four modes.

See the [control measurements](../bench/history/2026_12_20_with_branch_arguments/README.md).
