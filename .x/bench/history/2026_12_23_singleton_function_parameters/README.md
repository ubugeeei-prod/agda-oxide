# Compare singleton indices inside function type arguments

Release A (8b5abf673) and B (the [change](../../../decisions/3657_singleton_function_parameters.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4000 and 1.2950 seconds
of user CPU. Maximum resident sizes were 205438976 and 205258752
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9025
and 2.8775 seconds with peak resident sizes of 286097408 and 286064640 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3425 and 1.2950 seconds
with peak resident sizes of 205733888 and 204734464 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6700 and 2.5125 seconds
with peak resident sizes of 286720000 and 285982720 bytes.

User CPU changed by -7.5% and -3.5% for Substitution, and by
-0.9% and -5.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
