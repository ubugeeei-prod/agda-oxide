# Inspect solved clause arguments before materializing their terms

Release A (def8dd75d) and B (the [change](../../../decisions/3281_applied_clause_scan.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4200 and 1.4050 seconds
of user CPU. Maximum resident sizes were 201981952 and 202358784
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.2650
and 2.4025 seconds with peak resident sizes of 274317312 and 274366464 bytes.

The first Function-universe run had 6.1% higher mean CPU for B. On a
repeat, [Substitution](substitution_repeat.tsv) averaged 0.9000 vs
0.9275 s (+3.1%, peaks 201834496 and 201981952 bytes), and
[Function-universe](function_universe_repeat.tsv) averaged 1.8450 vs
1.8150 s (peaks 273924096 and 273809408 bytes). Outputs matched within
each workload. Timing moved in both directions between batches. These
controls do not establish a speedup.

Single reference runs with the UniMath source root retained the same
31 definitions for permutations-standard-finite-types (13.95 vs 9.55 s
user, peaks 1096957952 vs 1090060288 bytes) and 10 for
products-of-finite-sequences-of-elements-commutative-semigroups (14.67
vs 10.12 s, 1105510400 vs 1100791808 bytes). Concurrent load differed.

For foundation/finite-sequences-set-quotients.lagda.md the external
memory guard interrupted 204776f3d at 12491161600 bytes. The change
on def8dd75d checked 65 definitions in 11.02 s user at 683966464 bytes.
There is no completed baseline timing for this comparison.
