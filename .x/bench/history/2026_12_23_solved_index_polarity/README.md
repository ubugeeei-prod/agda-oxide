# Read the inputs of solved index families during polarity analysis

Release A (b15e8db7c) and B (the [change](../../../decisions/3731_solved_index_polarity.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6650 and 1.6425 seconds
of user CPU. Maximum resident sizes were 205029376 and 204963840
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2175
and 3.2025 seconds with peak resident sizes of 292028416 and 291897344 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6150 and 1.6100 seconds
with peak resident sizes of 205307904 and 205455360 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1775 and 3.1675 seconds
with peak resident sizes of 291241984 and 291110912 bytes.

User CPU changed by -1.4% and -0.3% for Substitution, and by
-0.5% and -0.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
