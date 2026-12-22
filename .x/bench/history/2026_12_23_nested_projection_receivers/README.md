# Preserve operands under nested projections

Release A (bea75bd0e) and B (the [change](../../../decisions/3625_nested_projection_receivers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4825 and 1.4400 seconds
of user CPU. Maximum resident sizes were 204750848 and 204881920
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0225
and 2.9875 seconds with peak resident sizes of 286244864 and 286588928 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3075 and 1.2950 seconds
with peak resident sizes of 205029376 and 204947456 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3775 and 2.4225 seconds
with peak resident sizes of 286359552 and 286015488 bytes.

User CPU changed by -2.9% and -1.0% for Substitution, and by
-1.2% and 1.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
