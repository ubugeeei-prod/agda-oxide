# Infer relation indices before checking an applied operand

Release A (4322fc114) and B (the [change](../../../decisions/2845_applied_indexed_operand.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0100 and 1.0400 seconds
of user CPU. Maximum resident sizes were 202014720 and 202178560
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9950
and 2.1025 seconds with peak resident sizes of 290144256 and 290897920 bytes.
