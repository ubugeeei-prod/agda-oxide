# Retain parameter calls in inferred local record types

Release A (909f563c2) and B (the [change](../../../decisions/3430_local_record_parameters.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2625 and 1.1525 seconds
of user CPU. Maximum resident sizes were 204062720 and 204914688
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8725
and 1.9025 seconds with peak resident sizes of 280379392 and 281018368 bytes.

The first series showed higher peak memory in both workloads and slower
Function-universe runs. After the native tests finished, repeating
[Substitution](substitution_sequential.tsv) gave 0.9275 vs 0.9425 s
and 203833344 vs 203898880 bytes. [Function-universe](function_universe_sequential.tsv)
gave 1.8325 vs 1.8300 s and 282181632 vs 280494080 bytes.
Outputs still matched. The small CPU differences changed direction.
