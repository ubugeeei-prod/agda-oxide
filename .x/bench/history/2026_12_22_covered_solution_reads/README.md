# Avoid expanding solutions whose reads are already counted

Release A (170e8c8db) and B (the [change](../../../decisions/3555_covered_solution_reads.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4600 and 1.5500 seconds
of user CPU. Maximum resident sizes were 204570624 and 204275712
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0850
and 3.0750 seconds with peak resident sizes of 277610496 and 279183360 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9950 and 1.1250 seconds
with peak resident sizes of 204619776 and 204210176 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7625 and 1.7400 seconds
with peak resident sizes of 277495808 and 277053440 bytes.
Substitution used more CPU in both groups. Function-universe peak
memory increased in the first. Unrelated builds were active and
wall times varied considerably.

Repeat the alternating comparisons after the diagnostic build. Each group
of eight outputs agreed. [Substitution](substitution_final.tsv) averaged 1.2950 and 1.2100 seconds
with peak resident sizes of 204374016 and 204849152 bytes.
[Function-universe](function_universe_final.tsv) averaged 1.9175 and 1.7825 seconds
with peak resident sizes of 278462464 and 277970944 bytes.
Both final means decreased and Substitution peak memory increased.
The timing variation precludes a general speedup claim.
