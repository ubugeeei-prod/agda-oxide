# Respect indexed constructor quantities without K

Release A (e0f969ec9) and B (the [change](../../../decisions/3659_data_constructor_quantities.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0625 and 1.0625 seconds
of user CPU. Maximum resident sizes were 204816384 and 204783616
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0875
and 2.2200 seconds with peak resident sizes of 286261248 and 285376512 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0500 and 1.0175 seconds
with peak resident sizes of 205307904 and 204685312 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0425 and 2.2225 seconds
with peak resident sizes of 286883840 and 285589504 bytes.

User CPU changed by 0.0% and -3.1% for Substitution, and by
6.3% and 8.8% for Function-universe. These controls include
other activity on the host and establish no general speedup.
