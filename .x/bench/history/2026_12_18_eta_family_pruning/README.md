# Recognize eta-expanded neutral families during pruning

Release A (aea4a9b76) and B (the [change](../../../decisions/2524_eta_family_pruning.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7775 and 0.7850 seconds
of user CPU. Maximum resident sizes were 198393856 and 198606848
bytes respectively. Other checks ran concurrently.
