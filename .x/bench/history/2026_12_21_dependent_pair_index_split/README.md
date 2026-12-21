# Expose dependent fields before refining a pair index

Release A (d62ed8162) and B (the [change](../../../decisions/3443_dependent_pair_index_split.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1600 and 1.0300 seconds
of user CPU. Maximum resident sizes were 204587008 and 204177408
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6875
and 2.5450 seconds with peak resident sizes of 281444352 and 281755648 bytes.

After the native check, [Substitution](substitution_sequential.tsv)
averaged 0.9700 and 0.9400 seconds. Peak RSS grew by 49,152 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.9150
and 1.9850 seconds (+3.7%), with the slowest run last. Its mean
instruction count rose by less than 0.01%. Peak RSS fell by 1,343,488
bytes. Every output matched its control. Timing varied under concurrent
load, so these runs do not establish a speedup.
