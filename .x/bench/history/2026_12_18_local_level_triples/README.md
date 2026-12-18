# Meet opposite level bounds with a local atom

Release A (2d3b94cfc) and B (the [change](../../../decisions/2552_local_level_triples.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1700 and 1.1450 seconds
of user CPU. Maximum resident sizes were 198737920 and 198672384
bytes respectively. Other checks ran concurrently.
