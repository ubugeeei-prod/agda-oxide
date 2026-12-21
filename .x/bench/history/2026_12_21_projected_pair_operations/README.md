# Infer local pair operations under first projections

Release A (204776f3d) and B (the [change](../../../decisions/3272_projected_pair_operations.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3575 and 1.3700 seconds
of user CPU. Maximum resident sizes were 202997760 and 202309632
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3000
and 2.2875 seconds with peak resident sizes of 274530304 and 274579456 bytes.

Mean user CPU rose 0.9% on Substitution and fell 0.5% on
Function-universe. Both peak RSS differences were below 1 MiB.
The CPU ranges overlap and the instruction means differ by less than 0.2%.
