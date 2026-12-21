# Retry projected families underneath function types

Release A (054d3fd0c) and B (the [change](../../../decisions/3402_projected_function_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3200 and 1.2775 seconds
of user CPU. Maximum resident sizes were 204570624 and 205635584
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8675
and 1.9475 seconds with peak resident sizes of 273006592 and 275513344 bytes.

The first runs increased peak RSS by 1064960 and 2506752 bytes.
Mean user time on Function-universe rose by 4.3%. After the native
suite, [Substitution](substitution_sequential.tsv) averaged 0.8825
and 0.8700 s, and [Function-universe](function_universe_sequential.tsv)
averaged 1.7400 and 1.7375 s. Outputs matched and both repeat series
gave equal peak RSS across builds. The initial increase did not repeat.

The reference check on Equality's `src/Erased/Level-2.agda` used
91.10 and 73.70 s of user CPU with peak resident sizes of 1590542336
and 1590394880 bytes. The stopping conditions differ, so the times
do not measure a speedup.
