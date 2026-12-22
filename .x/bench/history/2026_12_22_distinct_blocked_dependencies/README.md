# Check the dependencies of distinct blocked fields

Release A (63b6ee1a1) and B (the [change](../../../decisions/3584_distinct_blocked_dependencies.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6150 and 1.6200 seconds
of user CPU. Maximum resident sizes were 204046336 and 204046336
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9725
and 2.9825 seconds with peak resident sizes of 278347776 and 278413312 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6075 and 1.6175 seconds
with peak resident sizes of 204374016 and 204046336 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9850 and 2.9475 seconds
with peak resident sizes of 279101440 and 279330816 bytes.

Substitution user CPU increased by 0.31% and 0.62%. Function-universe
increased by 0.34% and decreased by 1.26% on repeat. The mean retired
instruction counts changed by less than 0.1% throughout. These shared
machine timings do not show a general speedup.

## Earlier trial

Dropping the distinct-head condition increased Substitution user CPU
by 0.79% and 2.15% on repeat, and retired instructions by 0.68% and
0.59%. In a diagnostic sample after 17,000 metas, 83 of 86 pairs had
the same head, including pairs under a solution trail. Restrict the
probe to distinct heads and keep the original fallback. See the raw
[Substitution](all_substitution.tsv) and [repeat](all_substitution_repeat.tsv)
runs and [Function-universe](all_function_universe.tsv) and
[repeat](all_function_universe_repeat.tsv) runs for this discarded variant.

## Target

With the distinct-head change the release still exhausted the ordinary
checking budget in Circle.Induction (reference mode, 95.85 s user CPU,
1,470,529,536 bytes peak RSS). The 42 definitions in subfinite-indexing
checked identically in all four modes. No new module is counted.
