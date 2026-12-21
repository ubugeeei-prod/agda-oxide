# Recheck small level joins after section pruning

Release A (119b66155) and B (the [change](../../../decisions/3175_pruned_section_joins.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4200 and 1.4725 seconds
of user CPU. Maximum resident sizes were 202981376 and 202752000
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.4400
and 2.5475 seconds with peak resident sizes of 277315584 and 277823488 bytes.

Both first comparisons were slower by user CPU. A repeat gave
1.1600 and 1.2125 s with peaks of 202948608 and 202588160 bytes for
[substitution](substitution_repeat.tsv), and 2.2375 and 2.2050 s
with peaks of 276725760 and 277544960 bytes for
[function universe](function_universe_repeat.tsv). The function
universe peak was slightly higher in both runs. Since substitution
was slower twice, a [further 16 runs](substitution_balanced.tsv)
used both orders with less competing work. Means were 0.9300 and
0.9275 s with peaks of 202620928 and 202506240 bytes. All outputs
matched within each workload. Mean instructions differed by less
than 0.2% in every comparison. Timing varied with concurrent work.
