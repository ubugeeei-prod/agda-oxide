# Reuse completed checks of sibling function fields

Release A (97b1cf32a) and B (the [change](../../../decisions/3483_sibling_field_retries.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1050 and 1.1850 seconds
of user CPU. Maximum resident sizes were 203980800 and 204488704
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7950
and 1.7975 seconds with peak resident sizes of 285245440 and 285245440 bytes.

The [Substitution repeat](substitution_sequential.tsv) averaged
1.1375 and 1.1475 seconds with peak RSS of 205193216 and 205438976
bytes. The [Function-universe repeat](function_universe_sequential.tsv)
averaged 1.9625 and 2.0550 seconds with peak RSS of 285769728 and
286392320 bytes. Each set of eight outputs matched. Other workloads
were running. Both controls were slower on B in both batches, with
less than 0.3% difference in average retired instructions.

## Diagnostic workload

Both builds exceed the default step limit in TypeTopology's
`source/Locales/ScottLocale/ScottLocalesOfScottDomains.lagda`.
For [diagnosis](scott_domains.tsv), set `--max-steps 500000000` on
both builds with the same reference options and pinned include root.
All eight runs reported 942 definitions. Exclude these results from
the inventory.

With concurrent work, mean user CPU increased from 13.715 to 14.875
seconds. After the concurrent build and package run finished, mean
user CPU dropped from 12.205 to 9.980 seconds. Peak RSS on the repeat
fell from 577093632 to 511557632 bytes. Both batches used about 19%
fewer instructions on B.
