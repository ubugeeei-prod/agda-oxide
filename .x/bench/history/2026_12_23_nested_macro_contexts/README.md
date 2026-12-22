# Read module parameters from macros inside arguments

Release A (7c7cb4bcb) and B (the [change](../../../decisions/3631_nested_macro_contexts.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4375 and 1.3900 seconds
of user CPU. Maximum resident sizes were 205520896 and 204570624
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.4900
and 2.5250 seconds with peak resident sizes of 285949952 and 285605888 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1250 and 1.1050 seconds
with peak resident sizes of 204816384 and 204587008 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3800 and 2.3675 seconds
with peak resident sizes of 285376512 and 286670848 bytes.

User CPU changed by -3.3% and -1.8% for Substitution, and by
1.4% and -0.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.
