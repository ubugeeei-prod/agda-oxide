# Defer checked calls in the second field of a pair

Release A (2c75ddc45) and B (the [change](../../../decisions/3449_deferred_pair_proofs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9100 and 0.8875 seconds
of user CPU. Maximum resident sizes were 203571200 and 203620352
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7275
and 1.7300 seconds with peak resident sizes of 280313856 and 284639232 bytes.

On TypeTopology's [DecreasingList](decreasing_list.tsv), all eight
fresh checks of `source/Ordinals/Exponentiation/DecreasingList.lagda`
reported the same 396 definitions. With the same reference settings
and its own manifest roots, mean user CPU fell from 16.4375 to 11.8000
seconds. Peak RSS fell from 1,029,963,776 to 498,941,952 bytes. Mean
retired instructions fell by 37.3%.

Function-universe used 4,325,376 more peak bytes (+1.5%). One control
spanned a long wall-clock interruption. Compare user CPU and instructions,
not elapsed time, for that series.
