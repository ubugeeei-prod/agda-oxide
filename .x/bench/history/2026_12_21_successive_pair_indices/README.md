# Infer the next endpoint after a dependent split

Release A (710bfba2d) and B (the [change](../../../decisions/2981_successive_pair_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4800 and 1.4750 seconds
of user CPU. Maximum resident sizes were 203440128 and 202850304
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3050
and 2.3775 seconds with peak resident sizes of 277348352 and 277577728 bytes.

The first function-universe run showed higher CPU and RSS while
native tests ran. After those tests, [Substitution](substitution_repeat.tsv)
took 0.8950 and 0.8875 seconds with peaks of 202588160 and 202620928
bytes. The [function universe](function_universe_repeat.tsv) took
1.7250 and 1.7125 seconds with peaks of 275546112 and 275578880 bytes.
Both repeat outputs matched their controls. The small repeat RSS
increases are 32 KiB each. The CPU difference did not persist.
