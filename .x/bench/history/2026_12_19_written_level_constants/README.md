# Reject specialization of written universe levels

Release A (d838544b5) and B (the [change](../../../decisions/2800_written_level_constants.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3150 and 1.3575 seconds
of user CPU. Maximum resident sizes were 202227712 and 202194944
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8200
and 2.7825 seconds with peak resident sizes of 292634624 and 294223872 bytes.
