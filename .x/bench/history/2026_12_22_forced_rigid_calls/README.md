# Keep forced calls on unchanged variables

Release A (299d58d1d) and B (the [change](../../../decisions/3557_forced_rigid_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1575 and 1.1150 seconds
of user CPU. Maximum resident sizes were 204062720 and 204521472
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8200
and 1.7425 seconds with peak resident sizes of 277839872 and 277266432 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5275 and 1.5750 seconds
with peak resident sizes of 204734464 and 204374016 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8875 and 2.8425 seconds
with peak resident sizes of 277479424 and 278249472 bytes.
The repeated Substitution run used 3.1% more user CPU, reversing
the first comparison. Repeated Function-universe peak residency
rose by about 0.8 MB. Other workloads were active on this machine
during both sets. These controls do not establish a general speedup.
