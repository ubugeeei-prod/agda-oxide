# 2793. Reflect a local field before its enclosing use

Cubical Mini's Semiring builds an auxiliary record with an inferred
carrier. Its field tactic asks for the written family under restricted
reduction. A no-eta record stores its fields in a lazy copattern leaf,
outside the table of eager bodies used in [2768](2768_copattern_goal.md).
Follow exactly the context's number of plain binders to that leaf.
Keep the existing parameter, ownership and conversion checks.

The enclosing use can solve an open record parameter before a field
macro observes it. This made a test looking for the outer variable
succeed where Agda 2.8.0 sees a meta applied to that variable. Keep
the [early use](1908_local_copatterns.md) for ordinary field splits,
but check a final local copattern with a direct macro in source order.
For a restricted product ending in an excluded family, preserve the
open parameter applied to the explicit outer slots under one binder.
This inspection grants no permission to solve another goal. The test
checks both the index and the distinction between a variable and a
metavariable applied to it.

For an excluded family with open arguments, instantiate its checked
signature to recover the sort. A tactic may return a projection of
a pending instance. An unapplied method with function type cannot
be an inline non-eta constructor. Require the matching obligation,
context and receiver, and inspect its field type. The instance still
has to resolve. With two available instances the enclosing use picks
the natural-number method. An unsupported carrier fails both in Agda
and in the native test. An arbitrary projection of a local variable
remains outside this change.

[Package evidence and control](../bench/history/2026_12_19_cubical_mini_semiring/README.md).
