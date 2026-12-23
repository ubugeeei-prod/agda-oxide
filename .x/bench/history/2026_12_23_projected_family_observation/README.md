# Observe projected family arguments only during inspection

Release A (41d907690) and B (the [change](../../../decisions/3774_projected_family_observation.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.8025 and 1.8175 seconds
of user CPU. Maximum resident sizes were 204914688 and 203800576
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.3275
and 3.3350 seconds with peak resident sizes of 283983872 and 283312128 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7650 and 1.7425 seconds
with peak resident sizes of 204668928 and 204062720 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0525 and 2.9725 seconds
with peak resident sizes of 284082176 and 283082752 bytes.

User CPU changed by 0.8% and -1.3% for Substitution, and by
0.2% and -2.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
