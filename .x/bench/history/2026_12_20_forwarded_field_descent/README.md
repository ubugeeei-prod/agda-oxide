# Preserve the receiver of reexported record fields

Release A (5dee69aeb) and B (the [change](../../../decisions/2860_forwarded_field_descent.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3075 and 1.3375 seconds
of user CPU. Maximum resident sizes were 202211328 and 202588160
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3550
and 2.5225 seconds with peak resident sizes of 292503552 and 296124416 bytes.

The pair predates the concurrent Klein bottle updates. Under load from
the full test suite, mean user CPU increased by 0.0300 and 0.1675 seconds
respectively. Peak RSS rose by about 0.36 and 3.45 MiB. Wall time varied
substantially and mean retired instructions changed by less than 0.1%.
