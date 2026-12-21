# Check hidden pair endpoints before their projections

Release A (6b28294a6) and B (the [change](../../../decisions/3440_projected_endpoint_targets.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0350 and 1.0050 seconds
of user CPU. Maximum resident sizes were 203997184 and 204144640
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6875
and 2.6325 seconds with peak resident sizes of 281427968 and 280657920 bytes.

The initial series overlapped a build, with some processes taking
ten seconds of wall time. Both workloads used less CPU on average
in B. After native tests, repeating [Substitution](substitution_sequential.tsv)
gave 0.8850 and 0.8950 s with peaks of 203915264 and 203948032 bytes.
[Function-universe](function_universe_sequential.tsv) gave 1.7700 and
1.7600 s with peaks of 280379392 and 280264704 bytes. Outputs matched
throughout. Substitution's CPU difference changed direction.
