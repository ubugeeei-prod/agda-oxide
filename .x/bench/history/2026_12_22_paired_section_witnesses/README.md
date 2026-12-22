# Check both section witnesses before retrying record comparisons

Release A (73a581c55) and B (the [change](../../../decisions/3535_paired_section_witnesses.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5125 and 1.5350 seconds
of user CPU. Maximum resident sizes were 204374016 and 204652544
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9450
and 2.9575 seconds with peak resident sizes of 282460160 and 279232512 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2450 and 1.2950 seconds
with peak resident sizes of 204554240 and 204816384 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7375 and 1.7275 seconds
with peak resident sizes of 280674304 and 277725184 bytes.

Substitution took 0.0225 and 0.0500 more CPU seconds. Function-universe
took 0.0125 more and 0.0100 fewer seconds. Mean retired instruction
counts changed by less than 0.3% in each comparison. Peak RSS grew by
less than 0.3 MiB for Substitution and fell in both Function-universe
series.
