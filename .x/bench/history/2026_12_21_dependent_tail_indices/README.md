# Match an indexed witness inside a dependent pair

Release A (b4cbfdc66) and B (the [change](../../../decisions/2912_dependent_tail_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8350 and 0.8425 seconds
of user CPU. Maximum resident sizes were 201195520 and 201162752
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8650
and 1.8625 seconds with peak resident sizes of 292225024 and 292044800 bytes.

Mean CPU rose by 0.9% on Substitution and fell slightly on
Function-universe. Both peak resident sizes fell slightly. These
measurements precede integration of the concurrent forward map change.
