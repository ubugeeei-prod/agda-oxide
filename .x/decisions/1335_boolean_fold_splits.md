# Split on Booleans inside primitive recursion

[Decision 1317](1317_boolean_words.md) refused a Boolean split inside a
primitive recursion step, so a fold had to select through a helper that
computes both arguments. Agda places such a split in one of two places
in the case tree, and the [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml)
now accepts both.

## Inside a clause

When the natural split comes first, a step or seed clause can split on
a Boolean parameter. Lower it like a split in an inlined helper: each
arm runs on the same recursive answer and the arms merge word by word.
Within an arm the tested parameter equals that arm's constructor. A
recursive call may pass the constructor for that parameter, and the
recurrence checker accepts it as unchanged. The stride lookahead treats
a Boolean literal argument as unchanged and leaves the check to the
recurrence checker. A call passing the other constructor changes the
parameter and is refused.

## Before the recursion position

When the Boolean split comes first, each arm holds its own recursion.
If the call fixes that argument to a literal, select the arm once before
the fold is recognized, charging one visit. The fold then sees an
ordinary case tree, and each recursive call passes the same literal.
A runtime Boolean in this position is still refused, because it would
need a separate loop per arm.

## Evidence

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover a split in the
step, splits before the recursion position on a literal argument and
the refusal of a changing Boolean, in both evaluators. A
[command test](../../agda-oxide/bin/agx_test.ml) compares `ag2o run`, a
linked executable and a C host through the step limit. A fold selected
by a literal compiles to the same object as the fold without the
Boolean. The [measurements](../bench/history/2026_12_14_boolean_fold_splits/README.md)
compare a split in the step with the helper it replaces.
