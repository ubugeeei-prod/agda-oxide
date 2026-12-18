# Compare a partial environment operation with a local variable

Release A (0628fa3c2) and B (the [change](../../../decisions/2527_partial_environment_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8975 and 0.9250 seconds
of user CPU. Maximum resident sizes were 198557696 and 198492160
bytes respectively. Other checks ran concurrently.
