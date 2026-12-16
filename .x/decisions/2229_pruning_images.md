# Compare one image after ordinary pruning stalls

After [branch capture analysis](2228_branch_captures.md), graded-type-theory
stopped at `Graded/Erasure/Extraction/Properties.agda:452:109`. The
hole in `liftSubst _` is under a section binder. Its argument contains
a source index that is still present in the partial application of
`eraseSubst′`. Applying that map to a fresh variable removes the index.
Agda 2.8.0's `tc.meta.kill` trace on a reduced example shows the
resulting comparison at that fresh variable dropping the section slot.

Keep ordinary assignment and pruning first. If the hole remains
unsolved, inspect a visible function with one binder left before a
plain body. Exclude frozen goals, builtins, operand capture and active
rewriting. Charge work along the binders and try one image only when
it is stuck on a rigid variable. Compare both sides at the same fresh
point with ordinary conversion, including scope and occurrence checks.
A blocked image cannot itself be another partial map at this step.

The [regression](../../agda-oxide/semantics/elab/constraints/metas_projection_solutions_test.ml)
uses a neutral argument `block n (f n)`. Reading `n` in the map image
or using a matchable constructor argument keeps the goal unsolved in
Agda and all four processor modes. Both accept the original reduced
case and its `block n n` variant. Agda double-checked the
[colocated proof](../../agda-oxide/semantics/core/unify/unify_metavariables.agda).
Release kernel, elaboration and upstream acceptance and rejection
aliases passed 3,018 named cases. The
[measurements](../bench/history/2026_12_16_pruning_images/README.md)
include the extra inference cost. Images requiring more than one
argument remain outside this change.
