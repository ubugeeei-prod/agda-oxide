# Keep function field obligations for later projection equations

Release A (f59f5ea5d) and B (the [change](../../../decisions/2546_delayed_projection_types.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4600 and 1.4475 seconds
of user CPU. Maximum resident sizes were 198574080 and 198590464
bytes respectively. Other checks ran concurrently.
