# Retry aligned level arguments at declaration boundaries

Release A (9c7778e51) and B (the [change](../../../decisions/3218_aligned_level_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4450 and 1.3850 seconds
of user CPU. Maximum resident sizes were 201818112 and 201883648
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6825
and 2.7350 seconds with peak resident sizes of 277037056 and 277086208 bytes.

Substitution used less mean CPU in both runs. Function-universe
used 2.0% more CPU in the first run. In the same alternating order,
[Substitution](substitution_repeat.tsv) averaged 1.4500 and 1.4400 s
and [Function-universe](function_universe_repeat.tsv) averaged
2.7025 and 2.7075 s (+0.2%). Both repeats produced identical output.
Peak RSS on the repeat changed from 201981952 to 201916416 bytes
and from 276643840 to 277413888 bytes respectively. The runs under
concurrent load do not establish a speedup.
