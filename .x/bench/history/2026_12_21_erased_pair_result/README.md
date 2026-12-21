# Wait for erased parameters of a reconstructed pair

Release A (a85ae87af) and B (the [change](../../../decisions/3389_erased_pair_result.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1725 and 1.0725 seconds
of user CPU. Maximum resident sizes were 204750848 and 205291520
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8450
and 2.0950 seconds with peak resident sizes of 274415616 and 273088512 bytes.

Mean user CPU fell by 8.5% and rose by 13.6% respectively during
concurrent builds. The last Function-universe process took 5.59 seconds
of wall time. After the builds, the [Substitution](substitution_sequential.tsv)
and [Function-universe](function_universe_sequential.tsv) repeats showed
identical mean CPU times for both revisions at 0.8750 and 1.7175 seconds.
The outputs matched again. Peak RSS fell by 80 KiB in each repeat.
The focused tests also passed after integrating `5d0a0d6bf`.
