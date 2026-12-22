# Compare completed deferred applications in closure environments

Release A (c35522153) and B (the [change](../../../decisions/3570_deferred_capture_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7150 and 1.7100 seconds
of user CPU. Maximum resident sizes were 204406784 and 204193792
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9225
and 2.8825 seconds with peak resident sizes of 278593536 and 277626880 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5425 and 1.5200 seconds
with peak resident sizes of 204488704 and 204390400 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8400 and 2.8700 seconds
with peak resident sizes of 278642688 and 279052288 bytes.

Mean user CPU for Substitution fell by 0.3% and 1.5%. For
Function-universe it fell by 1.4% before rising by 1.1% on
the repeat. Peak residency fell for three comparisons and rose
by 409600 bytes on the Function-universe repeat. Elapsed time
varied under concurrent load. These controls show no uniform gain.
