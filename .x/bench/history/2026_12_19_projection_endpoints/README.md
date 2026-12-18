# Infer projected endpoints before checking reflexivity

Release A (bfddbed30) and B (the [change](../../../decisions/2625_projection_endpoints.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1550 and 0.9625 seconds
of user CPU. Maximum resident sizes were 200605696 and 201015296
bytes respectively. Other checks ran concurrently.

For Equality's `Tactic/Sigma-cong.agda` the same process order, options
and both manifest roots produced identical output across all runs.
A [broader trial](broad.tsv) against 228f7729f also considered arguments
without a written hole. Mean instructions rose from 33.06 to 33.71 billion
and user CPU rose from 2.4425 to 2.6025 seconds. We discarded that version.

The [narrower check](sigma.tsv) against bfddbed30 averaged 2.2800 and
2.4325 seconds of user CPU. A [repeat](repeat.tsv) after the unit tests
finished averaged 2.0875 and 2.0925 seconds, with peak resident sizes
of 377978880 and 377798656 bytes. Mean instructions differed by less
than 0.001% in the repeat. Other checks remained active.
