# Check dependencies of projected instance arguments

Release A (56d916986) and B (the [change](../../../decisions/3528_projected_instance_blockers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6700 and 1.6475 seconds
of user CPU. Maximum resident sizes were 204980224 and 204455936
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8200
and 2.9500 seconds with peak resident sizes of 282230784 and 281034752 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6225 and 1.6725 seconds
with peak resident sizes of 204800000 and 204439552 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8550 and 2.8250 seconds
with peak resident sizes of 282673152 and 281640960 bytes.
The initial Function-universe comparison took 0.1300 more CPU seconds
on B. The repeat took 0.0300 fewer. Substitution took 0.0500 more CPU
seconds on repeat. All four mean instruction counts changed by less
than 0.1%. Other processes were active during both series.
