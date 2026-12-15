# Separate sort equality and metavariable pruning

Place sort and level equality in Unify_sorts and keep the operations
that narrow or solve a metavariable in Unify_metavariables. Pass the
existing conversion entry points to the judgments that recurse into
ordinary terms. Traverse both atom inclusions in their original order
and call the supplied comparison with all arguments.

Name the path shapes that admit a transposed face or an older coordinate.
Their checks still guard the same assignment and endpoint replay. The
level and path probes retain the existing term bounds and rejection
cases.

Unify now occupies 1,677 lines. The three affected specifications
passed with Agda 2.8.0, and the full native suite still passes all 252
cases. Thirty-seven allocation controls improved and 64 matched.
Suite instruction counts stayed within the observed variation.

[Measurements](../bench/history/2026_12_15_unify_sort_pruning/README.md)
