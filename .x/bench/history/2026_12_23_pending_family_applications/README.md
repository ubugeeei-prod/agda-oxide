# Recover the sort of a pending family application

Release A (b5e2f593e) and B (the [change](../../../decisions/3621_pending_family_applications.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5075 and 1.5000 seconds
of user CPU. Maximum resident sizes were 204750848 and 204701696
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0125
and 2.9500 seconds with peak resident sizes of 287031296 and 286654464 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3950 and 1.3925 seconds
with peak resident sizes of 204439552 and 205078528 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6000 and 2.7150 seconds
with peak resident sizes of 285917184 and 285933568 bytes.

User CPU changed by -0.5% and -0.2% for Substitution, and by
-2.1% and 4.4% for Function-universe. These controls include
other activity on the host and establish no general speedup.
