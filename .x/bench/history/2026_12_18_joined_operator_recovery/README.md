# Use joined delimiters to recover a shared operator opening

Release A (891e44696) and B (the [change](../../../decisions/2517_joined_operator_recovery.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2725 and 1.1600 seconds
of user CPU. Maximum resident sizes were 200015872 and 199245824
bytes respectively. Other checks ran concurrently.
