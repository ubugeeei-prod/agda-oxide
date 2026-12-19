# Infer relation indices before checking an applied operand

The [relation rule](2221_blocked_family_indices.md) handles
`lift proof value`. In Equality's Category, the value supplied to
`mono` is itself an application of the lifting lemma. Reducing
the result before the proof has fixed its indices misses two
implicit binders.

Allow an application headed by a name in the same position. Keep
the checks for a shared family and both blocking indices. Exclude
macros on either side and use ordinary left-to-right checking,
including hidden argument insertion and final conversion.

Agda 2.8.0 with double checking and the release checker accept
the applied operand and lifted unit reductions and reject the
wrong input family. Category and Structure-identity-principle
pass in all four modes. Functor remains blocked at line 270.
Both controls used slightly more CPU and peak memory while
the package checks ran in parallel.

See the [control measurements](../bench/history/2026_12_20_applied_indexed_operand/README.md).
