# Retry repeated universe joins before expanding the proof fields

Build A used d40ec1a07. Build B added the
[unification change](../../../decisions/3752_pending_level_arguments.md) to that revision.
Both release builds checked Abstract Binding Trees' `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1900 and 1.1100 seconds
of user CPU. Maximum resident sizes were 204980224 and 204963840
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7500
and 2.6425 seconds with peak resident sizes of 290668544 and 292093952 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4725 and 1.4525 seconds
with peak resident sizes of 204865536 and 204767232 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6400 and 2.5475 seconds
with peak resident sizes of 290848768 and 290488320 bytes.

User CPU changed by -6.7% and -1.4% for Substitution, and by
-3.9% and -3.5% for Function-universe. These controls include
other activity on the host and establish no general speedup. The first
Substitution run of B took 15.94 seconds of wall time and 0.97 seconds
of user CPU. All samples, including this delay, are in the tables.
