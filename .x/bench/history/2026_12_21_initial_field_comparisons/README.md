# Reuse expensive field comparisons before the first assignment

Release A (d44ab2ab1) and B (the [change](../../../decisions/3406_initial_field_comparisons.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2175 and 1.2800 seconds
of user CPU. Maximum resident sizes were 205471744 and 204996608
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7600
and 1.7425 seconds with peak resident sizes of 273432576 and 273448960 bytes.

The initial Substitution CPU increase was 5.1%. In a sequential
repeat after the native checks, [Substitution](substitution_sequential.tsv)
averaged 0.8975 and 0.9050 seconds with peak resident sizes of
204046336 and 203833344 bytes. [Function-universe](function_universe_sequential.tsv)
averaged 1.7600 and 1.7450 seconds with peaks of 273432576 and
273596416 bytes. All eight outputs agreed for each repeat.

A single reference check of Equality's `src/Erased/Level-2.agda` per
build again produced the same resource diagnostic. User CPU rose
from 39.52 to 46.69 seconds under different machine load and peak RSS
from 1599258624 to 1605419008 bytes. Retired instructions decreased
from 610011294434 to 587725608876. Neither measurement covers a
completed module.
