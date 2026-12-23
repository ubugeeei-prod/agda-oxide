# Recognize local field projections inside solved arguments

Release A (d2d2fc1b7) and B (the [change](../../../decisions/3763_projected_pattern_solutions.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7525 and 1.7725 seconds
of user CPU. Maximum resident sizes were 204029952 and 204914688
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1825
and 3.2175 seconds with peak resident sizes of 284557312 and 284049408 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6725 and 1.6600 seconds
with peak resident sizes of 204029952 and 203964416 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.3325 and 3.3325 seconds
with peak resident sizes of 282673152 and 283869184 bytes.

User CPU changed by 1.1% and -0.7% for Substitution, and by
1.1% and 0.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
