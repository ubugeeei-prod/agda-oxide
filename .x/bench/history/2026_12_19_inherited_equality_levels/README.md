# Link universes of inherited carriers in the same context

Release A (de2ad77e1) and B (the [change](../../../decisions/2794_inherited_equality_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8200 and 0.8225 seconds
of user CPU. Maximum resident sizes were 201654272 and 201654272
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7875
and 1.8050 seconds with peak resident sizes of 289767424 and 295075840 bytes.
