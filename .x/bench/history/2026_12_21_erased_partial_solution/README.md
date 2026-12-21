# Reduce partial definitions in inferred runtime functions

Release A (a32d48919) and B (the [change](../../../decisions/3390_erased_partial_solution.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1175 and 1.1550 seconds
of user CPU. Maximum resident sizes were 204587008 and 204374016
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7775
and 1.7550 seconds with peak resident sizes of 272531456 and 272547840 bytes.

Mean CPU rose 3.4% on Substitution and fell 1.3% on Function-universe
during the builds. After the builds the [Substitution](substitution_sequential.tsv)
and [Function-universe](function_universe_sequential.tsv) repeats gave
identical outputs again. CPU changed from 0.9075 to 0.9050 seconds
and 1.7625 to 1.7500 seconds. Peak RSS was unchanged on Substitution
and rose 64 KiB on Function-universe.
