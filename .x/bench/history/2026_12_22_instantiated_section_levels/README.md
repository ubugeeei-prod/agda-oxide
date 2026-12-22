# Check a section level at its record instance

Release A (2ede2d4a3) and B (the [change](../../../decisions/3525_instantiated_section_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0925 and 0.9625 seconds
of user CPU. Maximum resident sizes were 204587008 and 205570048
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7050
and 1.7250 seconds with peak resident sizes of 281116672 and 280576000 bytes.

After the workspace check, repeating
[Substitution](substitution_sequential.tsv) and
[Function-universe](function_universe_sequential.tsv) gave 1.1575 vs
1.1850 and 1.9525 vs 1.8225 user seconds. All eight outputs agreed
per module. The direction of both timing differences changed between
series. Function-universe used up to 1,064,960 more resident bytes in
the repeat, and both mean instruction counts were within 0.1%.
No speedup is established.

On TypeTopology's `source/Ordinals/Exponentiation/Taboos.lagda`, the
reference diagnostic changed from an open argument at 593:22 (14.44
user seconds, 785,432,576 bytes peak RSS) to resource exhaustion in a
later equation (26.62 user seconds, 1,131,249,664 bytes). These are
different stopping points under concurrent work.
