# Check the first field before deferring a shared section

Release A (39dc089c1) and B (the [change](../../../decisions/3531_shared_section_pairs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9050 and 0.9025 seconds
of user CPU. Maximum resident sizes were 204161024 and 204161024
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7175
and 1.7225 seconds with peak resident sizes of 280264704 and 280494080 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9350 and 0.9400 seconds
with peak resident sizes of 204177408 and 204177408 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7050 and 1.7075 seconds
with peak resident sizes of 280231936 and 280281088 bytes.
Mean user CPU for Substitution fell by 0.0025 s initially and rose by
0.0050 s on the repeat. Function-universe rose by 0.0050 s and 0.0025 s.
Mean instruction counts stayed within 0.1% in each group.
