# Solve a level maximum below a larger numeral

Release A (aa0d2bf28) and B (the [change](../../../decisions/3423_closed_level_maximum.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4325 and 1.4975 seconds
of user CPU. Maximum resident sizes were 204308480 and 204259328
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3400
and 2.2400 seconds with peak resident sizes of 281657344 and 282066944 bytes.

Substitution's mean CPU cost increased by 4.5% on the first
series. After the native checks, [Substitution](substitution_sequential.tsv)
averaged 0.9425 and 0.9875 seconds, a 4.8% increase. Its median
fell from 0.94 to 0.93 seconds. [Function-universe](function_universe_sequential.tsv)
averaged 1.8750 and 1.7875 seconds. The repeated outputs matched.
The mean instruction counts differed by less than 0.2% in each
series. Peak resident sizes were within 0.3% of the baseline.

With the Equality descriptor the reference checker advanced from
an unsolved level at 288:99 to a resource failure in
`Quotient/Families-of-equivalence-classes.agda` after 38.31 seconds
of user CPU, peaking at 1,996,537,856 bytes. The outcomes differ,
so the two runs cannot be used for a speed comparison.
