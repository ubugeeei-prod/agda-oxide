# Keep family applications in checked clause targets

Release A (13ea2ee66) and B (the [change](../../../decisions/3478_checked_clause_targets.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9375 and 0.9850 seconds
of user CPU. Maximum resident sizes were 203603968 and 203849728
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7425
and 2.7925 seconds with peak resident sizes of 286343168 and 287735808 bytes.

With other checks active, user CPU increased by 5.1% and 1.8%.
Repeating after verification, [Substitution](substitution_sequential.tsv)
averaged 0.8975 seconds on both builds with peak RSS of 203489280 and
203358208 bytes. [Function-universe](function_universe_sequential.tsv)
averaged 1.7525 and 1.7625 seconds with peak RSS of 284819456 and
285933568 bytes. Each set of eight outputs matched.
