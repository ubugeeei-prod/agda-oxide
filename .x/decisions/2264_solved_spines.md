# 2264. Keep exposed solutions through immediate conversion fallback

To compare a retained application before reducing it, the lossy solver
applies the spine of a solved metavariable once. When the comparison
fails, ordinary conversion forces the original pair and repeats exactly
that application. In GroupPath, one application can open many nested
isomorphisms.

Return the two exposed values with the verdict in an unboxed triple.
Only the immediate forcing step may consume them. Keep the original
terms for blocked equations. The first pass already checks the depth
at which the second application would run. A failed speculative
comparison restores assignments. Require the original solution count,
lossy inference, no operand capture and inactive rewriting for reuse.
Keep the Boolean comparison operation for other callers.

[Regression cases](../../agda-oxide/semantics/core/unify/unify_lambda_reads_test.ml)
compare both operand orders against an explicit application, check a
wrong variable, and retain the distinct costs of marked and unique
inference in four evaluators. The tests failed before the change.
All 3,044 cases in the core, elaboration and upstream fixture suites
passed. The unchanged injectivity and conversion models pass upstream
Agda 2.8.0 and all four evaluator modes.

[Process measurements](../bench/history/2026_12_16_solved_spines/README.md)
show lower work on GroupPath but no wall time improvement. Repeated
reductions of identical nested calls remain expensive. Can an individual
reduction share them without keeping arguments after it returns?
