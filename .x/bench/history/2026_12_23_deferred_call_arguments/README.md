# Compare deferred calls after a local assignment

Release A (7dc1dc435) and B (the [change](../../../decisions/3692_deferred_call_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6525 and 1.6950 seconds
of user CPU. Maximum resident sizes were 204832768 and 205144064
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1225
and 3.0475 seconds with peak resident sizes of 289374208 and 289095680 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5650 and 1.5750 seconds
with peak resident sizes of 204963840 and 204980224 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7625 and 2.7600 seconds
with peak resident sizes of 290963456 and 289619968 bytes.

User CPU changed by 2.6% and 0.6% for Substitution, and by
-2.4% and -0.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.
