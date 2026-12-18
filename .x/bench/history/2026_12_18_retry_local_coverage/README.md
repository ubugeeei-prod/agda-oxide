# Retry coverage when a local index is still open

Release A (d223d8833) and B (the [change](../../../decisions/2542_retry_local_coverage.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8825 and 0.9750 seconds
of user CPU. Maximum resident sizes were 198557696 and 198688768
bytes respectively. Other checks ran concurrently.
