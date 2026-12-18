# Use the free projection after a rigid call fixes the first field

Release A (77009ad1b) and B (the [change](../../../decisions/2532_blocked_first_field.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3650 and 1.3150 seconds
of user CPU. Maximum resident sizes were 198868992 and 198737920
bytes respectively. Other checks ran concurrently.
