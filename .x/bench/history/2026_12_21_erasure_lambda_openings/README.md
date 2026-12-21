# Reuse costly lambda openings within an erasure check

Release A (1203a321f) and B (the [change](../../../decisions/3405_erasure_lambda_openings.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9100 and 0.9150 seconds
of user CPU. Maximum resident sizes were 204046336 and 204144640
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0400
and 1.7425 seconds with peak resident sizes of 275038208 and 273743872 bytes.

Substitution used 5 ms more mean user CPU and 98,304 more peak
resident bytes. Function-universe ran faster on average but the
last two A runs were slower than the others. Its mean instruction
count rose by 0.28%. These controls show no consistent speedup.

One reference check of Equality's `src/Erased/Level-2.agda` per build
reached the unchanged step limit with identical diagnostics. A and B
used 73.70 and 39.52 seconds of user CPU, 944,620,745,432 and
610,011,294,434 retired instructions and peak resident sizes of
1,590,394,880 and 1,599,258,624 bytes. Both completed the erasure
walk. The samples cover different amounts of subsequent conversion
work and do not predict the cost of checking the whole file.
