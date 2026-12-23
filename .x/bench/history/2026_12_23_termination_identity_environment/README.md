# Open function parameters directly under the identity substitution

Release A (2f3267006) and B (the [change](../../../decisions/3759_termination_identity_environment.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6800 and 1.6575 seconds
of user CPU. Maximum resident sizes were 203440128 and 203653120
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1125
and 3.1150 seconds with peak resident sizes of 285245440 and 284983296 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6175 and 1.6175 seconds
with peak resident sizes of 203259904 and 203161600 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1325 and 3.0925 seconds
with peak resident sizes of 284573696 and 285655040 bytes.

User CPU changed by -1.3% and 0.0% for Substitution, and by
0.1% and -1.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
