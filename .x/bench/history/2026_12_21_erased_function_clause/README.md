# Check erased captures after function clause inversion

Release A (64c3b9143) and B (the [change](../../../decisions/3378_erased_function_clause.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8975 and 0.8875 seconds
of user CPU. Maximum resident sizes were 203997184 and 204259328
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7700
and 1.7450 seconds with peak resident sizes of 273858560 and 273973248 bytes.

Mean CPU times were slightly lower on both controls. Peaks rose by
262144 and 114688 bytes. The longest Substitution run took 1.64
seconds of wall time despite using 0.90 seconds of user CPU.
The controls show no general performance improvement.
