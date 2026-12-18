# Recover a projection beside a reconstructed eta pair

Release A (e15cc968c) and B (the [change](../../../decisions/2556_independent_eta_projection.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8275 seconds
of user CPU. Maximum resident sizes were 199131136 and 199311360
bytes respectively. Other checks ran concurrently.
