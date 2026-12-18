# Reindex refinements of enclosing variables in nested abstractions

Release A (f1a25f6ae) and B (the [change](../../../decisions/2548_reindex_outer_refinements.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8450 and 0.8625 seconds
of user CPU. Maximum resident sizes were 199114752 and 198672384
bytes respectively. Other checks ran concurrently.
