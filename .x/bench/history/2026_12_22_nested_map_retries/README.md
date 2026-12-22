# Bound retry searches in nested map results

Release A (094bb72e5) and B (the [change](../../../decisions/3562_nested_map_retries.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5825 and 1.5575 seconds
of user CPU. Maximum resident sizes were 204537856 and 204341248
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9600
and 2.9650 seconds with peak resident sizes of 277315584 and 277544960 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5525 and 1.5450 seconds
with peak resident sizes of 204357632 and 204390400 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9700 and 2.9150 seconds
with peak resident sizes of 276889600 and 277364736 bytes.
Function-universe used 0.2% more user CPU in the first comparison
and 1.9% less on repeat. Its peak residency increased by 229,376
and 475,136 bytes. Elapsed times in the first set varied from
7.02 to 26.47 seconds under load. These controls do not establish
a general speedup.
