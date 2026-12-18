# Recognize the remaining domain after an early split in a rewrite

Release A (8937c7dcf) and B (the [change](../../../decisions/2539_partial_split_rewrite.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9800 and 1.0400 seconds
of user CPU. Maximum resident sizes were 199622656 and 199737344
bytes respectively. Other checks ran concurrently.
