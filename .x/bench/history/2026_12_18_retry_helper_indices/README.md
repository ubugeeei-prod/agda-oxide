# Retry implicit equations before the final local split

Release A (b661c9c05) and B (the [change](../../../decisions/2543_retry_helper_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8850 and 0.9650 seconds
of user CPU. Maximum resident sizes were 198819840 and 199360512
bytes respectively. Other checks ran concurrently.
