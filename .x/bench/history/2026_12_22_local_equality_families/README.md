# Keep completed families in inferred local equalities

Release A (f06f806e5) and B (the [change](../../../decisions/3563_local_equality_families.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5950 and 1.6100 seconds
of user CPU. Maximum resident sizes were 204652544 and 204390400
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0975
and 3.1850 seconds with peak resident sizes of 278151168 and 278200320 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5300 and 1.5800 seconds
with peak resident sizes of 204505088 and 204210176 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9400 and 2.9575 seconds
with peak resident sizes of 277102592 and 277725184 bytes.

Mean user CPU increased by 0.9% and 3.3% for Substitution and by
2.8% and 0.6% for Function-universe. Peak residency fell slightly
for Substitution and rose by up to 622592 bytes for Function-universe.
Elapsed times varied under shared machine load. The benefit observed
here is the smaller step budget for the inferred equality.
