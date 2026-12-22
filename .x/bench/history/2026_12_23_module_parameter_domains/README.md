# Read module parameters in their own context prefix

Release A (e67622a3a) and B (the [change](../../../decisions/3629_module_parameter_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5800 and 1.5850 seconds
of user CPU. Maximum resident sizes were 204914688 and 205062144
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0075
and 3.1300 seconds with peak resident sizes of 288145408 and 286588928 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0800 and 1.1375 seconds
with peak resident sizes of 204668928 and 204439552 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.1300 and 2.1250 seconds
with peak resident sizes of 285409280 and 285278208 bytes.

User CPU changed by 0.3% and 5.3% for Substitution, and by
4.1% and -0.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
