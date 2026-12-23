# Keep applied families in projected lambda signatures

Release A (3df54f640) and B (the [change](../../../decisions/3713_binder_projection.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7325 and 1.6900 seconds
of user CPU. Maximum resident sizes were 204898304 and 204996608
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2700
and 3.2100 seconds with peak resident sizes of 289603584 and 290553856 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7475 and 1.7250 seconds
with peak resident sizes of 205111296 and 204914688 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.3025 and 3.2975 seconds
with peak resident sizes of 289374208 and 289193984 bytes.

User CPU changed by -2.5% and -1.3% for Substitution, and by
-1.8% and -0.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
