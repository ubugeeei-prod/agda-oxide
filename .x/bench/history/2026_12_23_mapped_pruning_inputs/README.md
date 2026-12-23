# Keep the arguments of paired maps during pruning

Release A (09bdcd8ba) and B (the [change](../../../decisions/3758_mapped_pruning_inputs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6475 and 1.6150 seconds
of user CPU. Maximum resident sizes were 203341824 and 202981376
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1225
and 3.1675 seconds with peak resident sizes of 285048832 and 285294592 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7175 and 1.6675 seconds
with peak resident sizes of 202964992 and 203096064 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0825 and 3.0650 seconds
with peak resident sizes of 284688384 and 284803072 bytes.

User CPU changed by -2.0% and -2.9% for Substitution, and by
1.4% and -0.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
