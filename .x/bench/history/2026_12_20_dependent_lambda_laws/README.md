# Check pattern lambda laws with the enclosing definition

Release A (e8f54f444) and B (the [change](../../../decisions/2849_dependent_lambda_laws.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8375 and 0.8350 seconds
of user CPU. Maximum resident sizes were 201801728 and 201736192
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7500
and 1.7600 seconds with peak resident sizes of 290193408 and 291536896 bytes.

One run recorded 142 seconds of wall time for 1.77 seconds of user CPU.
The preceding Function-universe series also had a wall time interruption
of over 800 seconds. The repeated series retains the outlier. User CPU
on Function-universe increased by 0.01 seconds and peak RSS by about
1.3 MiB. These measurements do not establish a speedup.
