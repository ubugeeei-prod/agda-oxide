# Compare partial constructor results during instance trials

Release A (1a2a60365) and B (the [change](../../../decisions/2511_constructor_result_trials.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8150 seconds
of user CPU. Maximum resident sizes were 198885376 and 198885376
bytes respectively. Other checks ran concurrently.
