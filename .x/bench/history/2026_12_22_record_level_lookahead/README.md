# Look for an open level before reading a record family

Release A (9db2df6b3) and B (the [change](../../../decisions/3532_record_level_lookahead.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0100 and 1.0700 seconds
of user CPU. Maximum resident sizes were 204505088 and 204668928
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5700
and 2.4325 seconds with peak resident sizes of 283361280 and 282329088 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0375 and 1.1100 seconds
with peak resident sizes of 205717504 and 204865536 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0875 and 2.1725 seconds
with peak resident sizes of 280739840 and 281493504 bytes.
Substitution used 0.0600 s and 0.0725 s more user CPU in the two groups.
Function-universe used 0.1375 s less initially and 0.0850 s more on the
repeat. Mean instruction counts changed by less than 0.3% in both
workloads. These measurements do not establish a general speedup.
