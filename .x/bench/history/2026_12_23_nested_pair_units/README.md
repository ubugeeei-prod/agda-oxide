# Infer projections through nested pairs ending in eta units

Release A (1f3bb0d98) and B (the [change](../../../decisions/3676_nested_pair_units.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2650 and 1.2825 seconds
of user CPU. Maximum resident sizes were 205111296 and 204800000
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7250
and 2.7775 seconds with peak resident sizes of 290570240 and 290324480 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9150 and 0.9300 seconds
with peak resident sizes of 204455936 and 204636160 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.8275 and 1.8300 seconds
with peak resident sizes of 288980992 and 289095680 bytes.

User CPU changed by 1.4% and 1.6% for Substitution, and by
1.9% and 0.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.
