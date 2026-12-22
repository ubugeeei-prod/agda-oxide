# Avoid forcing rigid solutions twice in retained calls

Release A (0d71efa48) and B (the [change](../../../decisions/3592_retained_rigid_index.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6500 and 1.6825 seconds
of user CPU. Maximum resident sizes were 204111872 and 205160448
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9675
and 2.9675 seconds with peak resident sizes of 279937024 and 275709952 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6125 and 1.6025 seconds
with peak resident sizes of 204128256 and 205946880 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9525 and 2.9350 seconds
with peak resident sizes of 278888448 and 276135936 bytes.

Mean Substitution user CPU rose by 1.97% and fell by 0.62% on repeat.
Function-universe was flat and then fell by 0.59%. Retired instructions
rose by 0.53% and 0.67% for Substitution, 0.25% and 0.18% for
Function-universe. The bounded inspection has a small cost. Neither
control establishes a speedup.

Circle.Induction reached a resource diagnostic at 94.53 s user CPU
and 2,494,234,624 bytes peak RSS. The monitor also requested termination
as the run ended. The earlier release was stopped at 2,216,181,760
bytes without a checker verdict. These peaks are not equivalent
workloads.

The four release modes still agree on all 42 definitions of
agda-unimath's subfinite-indexing with default limits.
