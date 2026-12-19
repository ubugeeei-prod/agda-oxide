# Keep a constructor sort open under a successor

Release A (b8845c418) and B (the [change](../../../decisions/2842_open_sort_successors.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8550 and 0.8600 seconds
of user CPU. Maximum resident sizes were 202113024 and 201900032
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8500
and 1.8725 seconds with peak resident sizes of 290095104 and 290111488 bytes.
