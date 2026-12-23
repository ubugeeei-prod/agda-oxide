# Keep a projected let index in its checked family

Release A (5e2c8d02f) and B (the [change](../../../decisions/3725_projected_let_index.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7325 and 1.7125 seconds
of user CPU. Maximum resident sizes were 205324288 and 205324288
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2150
and 3.2000 seconds with peak resident sizes of 290521088 and 290586624 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6450 and 1.6375 seconds
with peak resident sizes of 205357056 and 206176256 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2050 and 3.1425 seconds
with peak resident sizes of 291061760 and 290390016 bytes.

User CPU changed by -1.2% and -0.5% for Substitution, and by
-0.5% and -2.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
