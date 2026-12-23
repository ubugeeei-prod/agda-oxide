# Compare the arguments of calls blocked on one definition

Release A (1fd53c4b8) and B (the [change](../../../decisions/3697_blocked_call_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3800 and 1.5550 seconds
of user CPU. Maximum resident sizes were 204750848 and 204701696
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0650
and 3.1025 seconds with peak resident sizes of 289112064 and 289964032 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6375 and 1.5700 seconds
with peak resident sizes of 205045760 and 204718080 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.5675 and 2.6275 seconds
with peak resident sizes of 288604160 and 289488896 bytes.

User CPU changed by 12.7% and -4.1% for Substitution, and by
1.2% and 2.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
