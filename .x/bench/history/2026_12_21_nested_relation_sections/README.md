# Restrict section arguments through a nested relation field

Release A (2d5de355d) and B (the [change](../../../decisions/3400_nested_relation_sections.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6075 and 1.5650 seconds
of user CPU. Maximum resident sizes were 204324864 and 205062144
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3225
and 2.4375 seconds with peak resident sizes of 274350080 and 274333696 bytes.

The first series increased peak RSS on Substitution by 737280 bytes
and mean CPU time on Function-universe by 5.0%. After the native suite,
[Substitution](substitution_sequential.tsv) averaged 0.9725 and 0.9375 s.
[Function-universe](function_universe_sequential.tsv) averaged 1.9000
and 2.0475 s with peak RSS of 273956864 and 275398656 bytes.
The [repeat](function_universe_repeat.tsv) averaged 2.0225 and 1.7900 s.
The sign of the CPU change varied. All outputs matched per workload.

On Equality's `src/Erased/Level-2.agda`, the same reference command
took 82.40 and 91.10 s of user CPU with peaks of 1592705024 and
1590542336 bytes. B checked further, so these times measure different
amounts of work.
