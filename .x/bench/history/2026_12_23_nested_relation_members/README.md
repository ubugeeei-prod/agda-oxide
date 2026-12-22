# Recover copied members inside relation operands

Release A (7ea72669c) and B (the [change](../../../decisions/3630_nested_relation_members.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9425 and 0.9575 seconds
of user CPU. Maximum resident sizes were 204374016 and 204619776
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8775
and 1.8675 seconds with peak resident sizes of 285229056 and 285179904 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3950 and 1.4150 seconds
with peak resident sizes of 204816384 and 205389824 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4450 and 2.4625 seconds
with peak resident sizes of 285982720 and 285982720 bytes.

User CPU changed by 1.6% and 1.4% for Substitution, and by
-0.5% and 0.7% for Function-universe. These controls include
other activity on the host and establish no general speedup.
