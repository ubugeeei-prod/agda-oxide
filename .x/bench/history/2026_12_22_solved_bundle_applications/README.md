# Apply solved bundle projections with their evidence

Release A (82854d54a) and B (the [change](../../../decisions/3518_solved_bundle_applications.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0300 and 1.1975 seconds
of user CPU. Maximum resident sizes were 204570624 and 204259328
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7225
and 1.6850 seconds with peak resident sizes of 277544960 and 277544960 bytes.

Both series include a long wall-clock pause on this host. After the
workspace check, [Substitution](substitution_sequential.tsv) averaged
0.9275 vs 0.9725 user seconds and [Function-universe](function_universe_sequential.tsv)
1.6975 vs 1.7075. All eight outputs per module agreed. Substitution
was slower on both runs, with a repeat peak RSS increase of 655,360
bytes. Repeat mean instruction counts changed by -0.08% and +0.13%
respectively. No speedup is claimed.
