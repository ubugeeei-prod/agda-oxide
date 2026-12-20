# Infer endpoints from the remaining field of a pair

Release A (c67a99c4e) and B (the [change](../../../decisions/2900_pair_tail_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0400 and 1.0200 seconds
of user CPU. Maximum resident sizes were 200687616 and 201801728
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0475
and 1.9400 seconds with peak resident sizes of 294633472 and 292323328 bytes.

Peak RSS rose by 1,114,112 bytes on Substitution and fell on
Function-universe. Both CPU means fell, with considerable variation
in the first samples. The controls do not establish a speedup.
Both builds used the same base before concurrent trunk changes.
