# Check record values at the field quantity

Release A (e38fd3c84) and B (the [change](../../../decisions/3391_erased_record_field_values.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0600 and 0.9700 seconds
of user CPU. Maximum resident sizes were 205176832 and 205275136
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8925
and 2.2475 seconds with peak resident sizes of 272891904 and 273727488 bytes.

The concurrent run used 8.5% less mean CPU on Substitution and 18.8%
more on Function-universe. Peak RSS rose by 96 and 816 KiB respectively.
After compilation, [Substitution](substitution_sequential.tsv) and
[Function-universe](function_universe_sequential.tsv) again gave identical
outputs. Mean CPU changed from 0.8775 to 0.8800 and from 1.7175 to
1.7300 seconds. Peak RSS fell by 48 and 32 KiB respectively.
