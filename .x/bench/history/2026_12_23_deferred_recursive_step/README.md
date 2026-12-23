# Delay a recursive result passed to a local step

Release A (b97ac70af) and B (the [change](../../../decisions/3707_deferred_recursive_step.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6700 and 1.6275 seconds
of user CPU. Maximum resident sizes were 204750848 and 205570048
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.1625
and 3.1375 seconds with peak resident sizes of 288997376 and 288849920 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5500 and 1.5650 seconds
with peak resident sizes of 204865536 and 205307904 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0700 and 2.9925 seconds
with peak resident sizes of 289128448 and 290390016 bytes.

User CPU changed by -2.5% and 1.0% for Substitution, and by
-0.8% and -2.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.
