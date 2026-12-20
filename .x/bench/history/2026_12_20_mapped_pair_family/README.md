# Infer an independent family beside a mapped pair

Release A (8f300700e) and B (the [change](../../../decisions/2867_mapped_pair_family.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8050 and 0.8075 seconds
of user CPU. Maximum resident sizes were 201965568 and 201719808
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7725
and 1.7675 seconds with peak resident sizes of 292421632 and 290635776 bytes.

The first Substitution run includes a wall clock interruption.
Mean user CPU rose by 0.0025 seconds on Substitution and fell by
0.0050 seconds on Function-universe. Both changes are below the
timing resolution of an individual sample.
