# Retry prefix forms after a stranded delimiter

Release A (eacc691a8) and B (the [change](../../../decisions/2514_closed_operator_suffix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1275 and 1.0900 seconds
of user CPU. Maximum resident sizes were 198918144 and 199393280
bytes respectively. Other checks ran concurrently.
