# Compile nested record splits inside the opaque body

Release A (0ebc0d691) and B (the [change](../../../decisions/3638_opaque_nested_splits.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5325 and 1.5975 seconds
of user CPU. Maximum resident sizes were 205438976 and 204783616
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8800
and 2.8475 seconds with peak resident sizes of 286687232 and 286507008 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2125 and 1.2675 seconds
with peak resident sizes of 205275136 and 204996608 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4025 and 2.4250 seconds
with peak resident sizes of 285114368 and 285655040 bytes.

User CPU changed by 4.2% and 4.5% for Substitution, and by
-1.1% and 0.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
