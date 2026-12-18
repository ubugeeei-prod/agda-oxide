# Resolve record patterns against the scrutinee

Release A (6c443e73a) and B (the [change](../../../decisions/2522_private_record_patterns.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.7925 and 0.7925 seconds
of user CPU. Maximum resident sizes were 198492160 and 198426624
bytes respectively. Other checks ran concurrently.
