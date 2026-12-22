# Collect recursive calls while reading back large instance solutions

Release A (f6f84b104) and B (the [change](../../../decisions/3578_instance_call_readback.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6525 and 1.6325 seconds
of user CPU. Maximum resident sizes were 204701696 and 204587008
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8200
and 2.8125 seconds with peak resident sizes of 280117248 and 278233088 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5550 and 1.5600 seconds
with peak resident sizes of 204357632 and 203997184 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0075 and 3.0050 seconds
with peak resident sizes of 278216704 and 279986176 bytes.

Substitution used 1.2% less CPU, then 0.3% more. Function-universe
used 0.3% and 0.1% less CPU. Its second peak increased by 1,769,472
bytes. The other three peaks fell. Both sets ran under variable load.
The repeat overlapped a separate check of the combined changes with
027a9f5b7. These controls do not establish a general speedup.
