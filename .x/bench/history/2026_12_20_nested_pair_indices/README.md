# Refine a shared index in two captured pairs

Release A (8f65dd666) and B (the [change](../../../decisions/2890_nested_pair_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8300 and 0.8175 seconds
of user CPU. Maximum resident sizes were 201818112 and 201818112
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8225
and 1.8150 seconds with peak resident sizes of 293552128 and 291930112 bytes.

Both mean CPU times fell slightly. Peak RSS stayed level or fell.
The samples include a slow first wall time on A for each control.
They do not establish a speedup. Both builds used the same base before
integration with concurrent trunk changes.
