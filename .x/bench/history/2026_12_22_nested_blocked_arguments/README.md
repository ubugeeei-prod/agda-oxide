# Read pending siblings after closed arguments

Release A (1babe8273) and B (the [change](../../../decisions/3586_nested_blocked_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2800 and 1.4800 seconds
of user CPU. Maximum resident sizes were 203898880 and 204390400
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9775
and 2.9250 seconds with peak resident sizes of 278953984 and 280494080 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6250 and 1.6250 seconds
with peak resident sizes of 204029952 and 203882496 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9800 and 2.9775 seconds
with peak resident sizes of 279691264 and 278429696 bytes.

The first Substitution comparison regressed by 15.63% in user CPU.
The repeat showed equal means. Function-universe decreased by 1.76%
and 0.08% respectively. Retired instruction means changed by under
0.2% across all comparisons. Wall times varied widely under other
builds and checks. No general speedup is established.

Circle.Induction remains open. The previous release ran out of steps.
An external memory monitor stopped the new reference run after 72.35 s
of user CPU at a peak of 2,336,882,688 bytes, above the previous run's
1,470,529,536 bytes. A separate diagnostic run reached termination
analysis after the pending check. Neither run counts towards coverage.

The release also checked agda-unimath's subfinite-indexing at default
limits. All four modes reported the same 42 definitions as before.
