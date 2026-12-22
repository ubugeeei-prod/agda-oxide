# Delay record comparisons with repeated universe joins

Release A (e7efc338b) and B (the [change](../../../decisions/3524_repeated_product_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1100 and 1.2825 seconds
of user CPU. Maximum resident sizes were 204816384 and 205602816
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7200
and 1.7100 seconds with peak resident sizes of 281509888 and 280494080 bytes.

Substitution took more user CPU in the first series. Repeating the
[Substitution](substitution_sequential.tsv) and [Function-universe](function_universe_sequential.tsv)
controls after the workspace check gave 0.9400 vs 0.9125 and 1.7125 vs
1.7075 seconds. Eight outputs matched per module. A wall-clock pause
affected one Substitution run. The repeated peak RSS differences
were -131,072 and +49,152 bytes. No throughput change is established.

With the same options on TypeTopology's
`source/Ordinals/Exponentiation/Taboos.lagda`, A exhausted the step
budget (16.99 user seconds, 1,111,490,560 bytes peak RSS). B stopped
at an unresolved argument at 593:22 (14.44 user seconds, 785,432,576
bytes). These runs reached different diagnostics.
