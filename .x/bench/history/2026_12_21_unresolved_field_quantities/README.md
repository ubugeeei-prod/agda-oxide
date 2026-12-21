# Keep constructor quantities when parameters are unresolved

Release A (000312cc8) and B (the [change](../../../decisions/3393_unresolved_field_quantities.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2175 and 1.1625 seconds
of user CPU. Maximum resident sizes were 204898304 and 204849152
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1625
and 2.0425 seconds with peak resident sizes of 273170432 and 272859136 bytes.

Mean CPU fell by 4.5% on Substitution and 5.5% on Function-universe.
Peak RSS fell by 48 and 304 KiB respectively. Mean instruction counts
changed by less than 0.1%. Concurrent builds varied across samples,
so these timings do not establish a speedup.
