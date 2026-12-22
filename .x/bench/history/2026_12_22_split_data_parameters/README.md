# Retain completed calls inside data parameters at a split

Release A (fc6970c09) and B (the [change](../../../decisions/3560_split_data_parameters.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5875 and 1.5375 seconds
of user CPU. Maximum resident sizes were 204275712 and 204881920
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7625
and 2.7950 seconds with peak resident sizes of 277610496 and 277954560 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4650 and 1.4425 seconds
with peak resident sizes of 204931072 and 205193216 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7725 and 2.7800 seconds
with peak resident sizes of 278429696 and 277987328 bytes.
Function-universe used 1.2% more user CPU in the first comparison
and 0.3% more on repeat. Peak memory for Substitution increased
in both comparisons. Other jobs ran throughout, including during
a 13.29 second wall time outlier. The controls do not establish a
general speedup.
