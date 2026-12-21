# Reuse completed calls after solving a metavariable

Release A (f59acff6e) and B (the [change](../../../decisions/3397_solved_call_comparisons.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3350 and 1.3100 seconds
of user CPU. Maximum resident sizes were 204554240 and 205012992
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7925
and 1.7975 seconds with peak resident sizes of 272613376 and 272891904 bytes.

Substitution peak RSS increased by 458752 bytes. Function-universe
used 0.0050 s more mean user time and 278528 bytes more peak RSS.
The affected reference check of Equality's `src/Erased/Level-2.agda`
with the same options spent 43.68 s of user CPU and 1535311872 bytes
peak RSS before exhausting the step budget on A. B spent 87.63 s and
1590525952 bytes reaching the pattern binder error at 700:40.
These runs stop at different points and do not measure a speedup.
