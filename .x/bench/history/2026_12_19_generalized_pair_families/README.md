# Preserve the family of a generalized pair

Release A (3850ad24e) and B (the [change](../../../decisions/2620_generalized_pair_families.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9375 and 1.0425 seconds
of user CPU. Maximum resident sizes were 200802304 and 200376320
bytes respectively. Other checks ran concurrently.

The initial control used 11.2% more user CPU. A [second batch](repeat.tsv)
after the other local tests finished produced identical output with a mean
of 0.7875 seconds for both builds. Peak resident sizes were 200245248 and
200261632 bytes. The [Equality runs](parametrised.tsv) on
`Tactic/By/Parametrised.agda` with both manifest roots and the same options
produced identical output, averaging 3.4350 and 3.2025 seconds with peaks
of 465158144 and 464109568 bytes. Timing varied under concurrent load.
