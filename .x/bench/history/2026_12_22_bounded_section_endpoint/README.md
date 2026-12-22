# Recover a bounded section level from an independent equality

Release A (4ca4d0fc0) and B (the [change](../../../decisions/3534_bounded_section_endpoint.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5600 and 1.4950 seconds
of user CPU. Maximum resident sizes were 204652544 and 204980224
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6575
and 2.6650 seconds with peak resident sizes of 282116096 and 281772032 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4275 and 1.3600 seconds
with peak resident sizes of 204636160 and 205422592 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7225 and 2.8025 seconds
with peak resident sizes of 282394624 and 281264128 bytes.

Substitution used 0.0650 and 0.0675 fewer CPU seconds. Function-universe
used 0.0075 and 0.0800 more. Its mean retired instruction counts
changed by less than 0.2% in each series. Substitution's peak grew by
less than 1 MiB in both. These runs do not establish a general speedup.
