# Keep erased parameters in inferred pattern lambda types

Release A (cef0b3f85) and B (the [change](../../../decisions/3396_inferred_pattern_lambda_scope.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1850 and 1.1450 seconds
of user CPU. Maximum resident sizes were 205324288 and 204570624
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8250
and 1.9450 seconds with peak resident sizes of 272629760 and 273842176 bytes.

The first Function-universe series showed a 6.6% user CPU increase,
including a 2.49 s final B run. After the native suite finished,
[Substitution](substitution_sequential.tsv) averaged 0.9300 and 0.9200 s,
and [Function-universe](function_universe_sequential.tsv) averaged
1.7525 and 1.7475 s. Their respective peak resident sizes changed from
204111872 to 204079104 bytes and 272646144 to 272760832 bytes.
Outputs matched within each workload. The initial slowdown did not
repeat. These controls do not establish a speedup.
