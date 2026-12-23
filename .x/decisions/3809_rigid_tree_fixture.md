# Share the repeated rigid argument fixture

Move the tree used in the retained-call tests to the common
[unification fixtures](../../agda-oxide/semantics/core/unify/unify_fixture_test.ml).
Each fork uses the same child twice with another variable between
the occurrences. Adjacent repeats already have a separate shortcut.
Build the two sides independently to exercise structural matching.

The existing 457 native unification cases passed with the move alone.
Keep the call suite's local name and define the tree once so that
a post-solve regression can use the same shape. How much of this
tree should a single equation need to revisit after a solution?
