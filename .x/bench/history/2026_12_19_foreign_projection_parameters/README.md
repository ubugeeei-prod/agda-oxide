# Keep record parameters independent of a re-exporting section

Release A (37f59779f) and B (the [change](../../../decisions/2571_foreign_projection_parameters.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3850 and 1.3575 seconds
of user CPU. Maximum resident sizes were 200589312 and 200589312
bytes respectively. Other checks ran concurrently.
