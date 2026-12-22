# Retry an interrupted argument scan with the shared reserve

Release A (63b15d4fe) and B (the [change](../../../decisions/3558_applied_argument_retry.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5150 and 1.5050 seconds
of user CPU. Maximum resident sizes were 204865536 and 205619200
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8325
and 2.8100 seconds with peak resident sizes of 276758528 and 278069248 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5975 and 1.5950 seconds
with peak resident sizes of 204439552 and 204292096 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9725 and 2.8975 seconds
with peak resident sizes of 277184512 and 278216704 bytes.
Peak memory increased by 753,664 bytes for Substitution in the
first set and by 1,310,720 and 1,032,192 bytes for Function-universe
in the two sets. Other jobs were active throughout. The small CPU
differences do not establish a general speedup.
