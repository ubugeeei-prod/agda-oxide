# Infer a generalized carrier through an applied projection

Release A (8bef276ed) and B (the [change](../../../decisions/2797_projected_carrier_scope.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8050 and 0.8075 seconds
of user CPU. Maximum resident sizes were 201572352 and 201801728
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7825
and 1.7650 seconds with peak resident sizes of 295092224 and 289865728 bytes.
