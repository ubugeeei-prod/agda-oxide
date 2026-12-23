# Keep the outer pair of eager operands shared

Release A (2916294d5) and B (the [change](../../../decisions/3688_outer_operand_pair.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4475 and 1.3650 seconds
of user CPU. Maximum resident sizes were 205504512 and 204767232
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9425
and 2.9475 seconds with peak resident sizes of 290553856 and 289226752 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2700 and 1.2775 seconds
with peak resident sizes of 204619776 and 205275136 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.2200 and 2.1275 seconds
with peak resident sizes of 288653312 and 289046528 bytes.

User CPU changed by -5.7% and 0.6% for Substitution, and by
0.2% and -4.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
