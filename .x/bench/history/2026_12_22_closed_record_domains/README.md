# Check closed record domains before opening dependent families

Release A (658083df7) and B (the [change](../../../decisions/3536_closed_record_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0900 and 1.2350 seconds
of user CPU. Maximum resident sizes were 204210176 and 204587008
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1150
and 2.1075 seconds with peak resident sizes of 279150592 and 277544960 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4500 and 1.4925 seconds
with peak resident sizes of 204374016 and 204521472 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6875 and 2.5350 seconds
with peak resident sizes of 278478848 and 279019520 bytes.

Substitution used 0.1450 and 0.0425 more user CPU seconds.
Function-universe used 0.0075 and 0.1525 fewer. Mean instruction
counts differed by less than 0.1% per comparison. The controls ran
on a shared machine with package probes. They do not establish a
general speedup.
