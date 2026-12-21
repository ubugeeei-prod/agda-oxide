# Infer dependent functions before applying them to erased inputs

Release A (d0ae150be) and B (the [change](../../../decisions/3384_erased_dependent_function_input.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1175 and 1.2200 seconds
of user CPU. Maximum resident sizes were 205193216 and 204472320
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3625
and 2.1525 seconds with peak resident sizes of 274628608 and 273219584 bytes.

Mean user CPU rose 9.2% on Substitution and fell 8.9% on
Function-universe during concurrent verification. We repeated
[Substitution](substitution_sequential.tsv) and
[Function-universe](function_universe_sequential.tsv) in the same order.
The outputs matched. Mean user CPU rose from 1.1600 to 1.3175 seconds
and from 2.5625 to 2.6400 seconds respectively. Peak RSS rose 224 and
256 KiB in the repeat. Mean instruction counts changed by less than
0.1% on both workloads across both runs. The CPU increases warrant
a separate comparison without concurrent builds.

After the workspace build, [Substitution](substitution_after_build.tsv)
took 0.9225 vs 0.9500 seconds and [Function-universe](function_universe_after_build.tsv)
took 1.7550 vs 1.7700. Peak RSS changed by +640 and −224 KiB.
All outputs matched. Package checks were still running. The smaller
CPU increases persisted despite slightly lower instruction counts.
