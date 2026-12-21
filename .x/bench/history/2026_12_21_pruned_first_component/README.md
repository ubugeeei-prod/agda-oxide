# Recover an in-scope first component of a pruned call

Release A (eea8ee2a3) and B (the [change](../../../decisions/3152_pruned_first_component.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6025 and 1.5750 seconds
of user CPU. Maximum resident sizes were 202702848 and 202735616
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8350
and 2.8800 seconds with peak resident sizes of 277479424 and 277561344 bytes.

Function-universe user CPU rose 1.6% on the first run while substitution
fell 1.7%. In a repeat with identical output,
[substitution](substitution_repeat.tsv) averaged 1.5575 and 1.5400 s
with peaks of 202817536 and 203390976 bytes, and
[function universe](function_universe_repeat.tsv) averaged 2.9500 and
2.8625 s with peaks of 278265856 and 277348352 bytes. Peak memory rose
slightly on three of four comparisons. Instruction counts differed by
less than 0.2% on average in each comparison. Concurrent builds and
package runs limit timing precision.
