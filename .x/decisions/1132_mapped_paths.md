# Infer a mapped path under a binder

The presheaf reindexing proof in TypeCategory compares fibers under
a dependent pair. The equation for a missing path is of the form
`?p i = g (q i (fst s))`. The binder for the fiber comes after
the interval variable, so ordinary last-coordinate assignment cannot
handle the equation.

Extend the [outer path rule](1084_path_under_binder.md) to an earlier
rigid function applied to a path at that coordinate. An argument of
the path may be one projection of an earlier variable. Charge the
spine traversal and scope-check the entire proposed solution. Check
both faces, then replay the original mapped equation read-only in the
same transaction. A mismatch rolls back the assignment.

The [expression cases](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
distinguish wrong endpoints, a later argument to the map and both plain
and projected escapes through the path. Reduced cases agree with Agda
2.8.0. The original source advances from line 106 to line 168. More
general nested maps remain outside this rule.
