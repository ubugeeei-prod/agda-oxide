# Retain written equality goals over module parameters

Release A (58e30af62) and B (the [change](../../../decisions/3601_module_equality_goals.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5375 and 1.5050 seconds
of user CPU. Maximum resident sizes were 205160448 and 205488128
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9350
and 2.9750 seconds with peak resident sizes of 277430272 and 276561920 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6075 and 1.5825 seconds
with peak resident sizes of 205127680 and 205111296 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8875 and 2.8375 seconds
with peak resident sizes of 276955136 and 276578304 bytes.

User CPU changed by -2.1% and -1.6% for Substitution, and by
1.4% and -1.7% for Function-universe. These controls include
other activity on the host and establish no general speedup.
