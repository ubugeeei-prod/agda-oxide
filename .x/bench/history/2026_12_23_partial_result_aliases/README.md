# Recognize a named result type when comparing partial applications

Release A (9a6d122d8) and B (the [change](../../../decisions/3739_partial_result_aliases.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6400 and 1.6225 seconds
of user CPU. Maximum resident sizes were 205488128 and 205225984
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1850
and 3.2250 seconds with peak resident sizes of 290308096 and 289734656 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6875 and 1.6675 seconds
with peak resident sizes of 205570048 and 205225984 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2825 and 3.2900 seconds
with peak resident sizes of 289193984 and 291028992 bytes.

User CPU changed by -1.1% and -1.2% for Substitution, and by
1.3% and 0.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
