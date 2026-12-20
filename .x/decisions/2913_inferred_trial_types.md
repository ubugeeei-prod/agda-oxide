# 2913. Reflect checked domains and infer fresh types in speculative actions

An unsplit clause with variable patterns can supply a written domain
to both `getContext` and `inferType`. Require the same environment,
direct positions, a closed datatype or function shape and conversion
against the checked domain. Keep the existing restrictions on dependent
tails, excluded names and reordered contexts.

In a speculative action, `inferType unknown` introduces a fresh level
and a type over the original variables. Track both through the existing
checkpoint. Reuse the type only with the original spine and environment.
A discarded action may leave this pair fresh. A commit still has to
solve its obligations. Regression tests reject spine changes, escaped
holes, pending commits and mismatched reflected domains. The focused
suites passed 853 cases. How should a fresh type be transported between
equivalent extended contexts? See the
[measurements](../bench/history/2026_12_21_inferred_trial_types/README.md).
