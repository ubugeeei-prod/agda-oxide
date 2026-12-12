# Infer a path from consecutive interval applications

In `Cubical.Categories.Constructions.Slice.Base` at 157:54, the
dependent pair equality leaves a square to infer. The equation
compares `?s i j` with the morphism projection of `q j`. The solver
could infer a line but stopped when the outer path application was
itself blocked on an inner application.

Collect consecutive fresh interval variables in reverse application
order, charging a step for each dimension. Stop unless the underlying
metavariable is applied only to older variables. Ordinary assignment
still checks scope, occurrence and freezing. Keep each path eliminator
and compare both of its faces after assignment, beginning with the
innermost application. A mismatch or postponed constraint rolls back
the entire trial, including any endpoints inferred along the way.

Agda 2.8.0 with double checking and all four agx evaluators accept
the safe square in `metas_test.ml` and reject four failures covering
its four edges. The last two change only one edge while preserving
both faces of the first dimension. Agda reports unequal terms and
agx reports the unsolved metavariable after rollback.

Both checkers accept the first 162 lines of Slice.Base with the
module renamed, including the complete `SliceCat` definition. agx
checks 46 definitions there. The six unchanged package roots in
[decision 0834](0834_postfix_record_parameters.md) now stop at 264:22,
where transport in the proof of the right inverse does not compute.
No additional full root passes. See the
[paired line inference checks](../bench/history/2026_12_12_nested_path_assignment/README.md).
