# Keep the family of a map bound by a pair pattern

Release A (023a4ef74) and B (the [change](../../../decisions/3549_pattern_map_families.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9350 and 0.9050 seconds
of user CPU. Maximum resident sizes were 204111872 and 204062720
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7225
and 1.7500 seconds with peak resident sizes of 277430272 and 277528576 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0350 and 1.1125 seconds
with peak resident sizes of 204374016 and 204439552 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0050 and 2.3150 seconds
with peak resident sizes of 279281664 and 279920640 bytes.
The first repeat overlapped the diagnostic build. Both modules took more
CPU time and peak memory on that repeat. Function-universe was also
slower in the first group.

Repeat the alternating comparisons after the diagnostic build. Each group
of eight outputs agreed. [Substitution](substitution_final.tsv) averaged 0.9400 and 0.9450 seconds
with peak resident sizes of 204029952 and 205209600 bytes.
[Function-universe](function_universe_final.tsv) averaged 1.7350 and 1.7500 seconds
with peak resident sizes of 277446656 and 277495808 bytes.
Both mean CPU times and peak resident sizes increased slightly in
this final run. The package checks overlapped these comparisons.
