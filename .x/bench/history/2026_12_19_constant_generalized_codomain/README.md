# Restrict a codomain shared by an outer argument and a fresh binder

Release A (6be8329a1) and B (the [change](../../../decisions/2801_constant_generalized_codomain.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0650 and 1.0050 seconds
of user CPU. Maximum resident sizes were 202801152 and 202162176
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1150
and 2.2075 seconds with peak resident sizes of 293847040 and 292290560 bytes.
