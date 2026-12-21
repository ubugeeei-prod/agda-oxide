# Recognize closed solutions of nested pairs

Release A (aafb71ac4) and B (A with the [change](../../../decisions/3492_closed_nested_pairs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0575 and 0.9175 seconds
of user CPU. Maximum resident sizes were 203964416 and 203702272
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8925
and 1.8925 seconds with peak resident sizes of 286310400 and 286408704 bytes.

The default limit of 100 million steps rejected the pinned TypeTopology
module `Locales/ScottLocale/ScottLocalesOfScottDomains.lagda` on A with
resource exhaustion. B checked all 942 definitions under that limit.

For an equal-output comparison only, [four runs](scott_domains.tsv)
used 500 million steps with the same reference settings. All four
results matched. Mean user CPU was 13.66 seconds on A and 4.385 on B.
Peak RSS fell from 512802816 to 340803584 bytes. Concurrent builds
affected timings. The inventory uses only default-limit results.

Repeating both controls after native checks gave 0.9100 seconds each
for [Substitution](substitution_sequential.tsv) and 1.7450 versus
1.8150 for [Function-universe](function_universe_sequential.tsv)
(+4.0% user CPU despite similar instruction counts). Peak RSS rose
by 81920 and 1179648 bytes respectively. The first Substitution
run included a long wall-clock interruption. All output matched.
