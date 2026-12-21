# Delay a record comparison at an open universe join

Release A (ab51920a3) and B (the [change](../../../decisions/3434_delayed_product_comparison.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2125 and 1.3575 seconds
of user CPU. Maximum resident sizes were 204292096 and 204734464
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1400
and 2.1825 seconds with peak resident sizes of 281788416 and 281018368 bytes.

Both initial series showed higher mean CPU times. After the native
tests, repeating [Substitution](substitution_sequential.tsv) gave
0.9275 and 0.9200 s with peaks of 203833344 and 203915264 bytes.
[Function-universe](function_universe_sequential.tsv) took 1.8025 s
for both with peaks of 280330240 and 281198592 bytes. All outputs
matched. The initial CPU increase did not persist.

On TypeTopology's Ordinals.Exponentiation.Supremum, A ran out of
steps after 24.69 s of user CPU in reference mode. B checked all 595
definitions in 22.44 s of user CPU in the same mode. Those runs have
different outcomes and do not measure a speedup.
