# Reuse completed field comparisons after a solve

Release A (8d46ebb3e with the erasure change from c5c138465) and B (the [change](../../../decisions/3317_solved_field_comparisons.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
Both builds predate integration with 4f94bf2b6. All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3675 and 1.3600 seconds
of user CPU. Maximum resident sizes were 202801152 and 203276288
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5825
and 2.5075 seconds with peak resident sizes of 272859136 and 273891328 bytes.

Peak RSS increased by 464 KiB and 1008 KiB on the controls. Mean
instruction counts rose by 0.36% and 0.10% respectively.

Single diagnostic runs of Equality's `Modality/Basics.agda` used
25.32 and 21.79 seconds of user CPU and retired 307278054705 and
249461698212 instructions. A exhausted the step budget. B reached
an incomplete opaque signature at line 5259. Peak RSS rose from
881377280 to 1260208128 bytes as checking progressed. These unequal
outcomes do not measure a speedup or count toward coverage.
