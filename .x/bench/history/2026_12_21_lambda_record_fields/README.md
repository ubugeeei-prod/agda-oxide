# Track a split record field through a captured pattern lambda

Release A (98a5e7310) and B (the [change](../../../decisions/2907_lambda_record_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0925 and 0.9250 seconds
of user CPU. Maximum resident sizes were 200458240 and 201654272
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0500
and 1.9775 seconds with peak resident sizes of 294486016 and 292012032 bytes.

Peak RSS rose by 1,196,032 bytes on Substitution and fell on
Function-universe. Both mean CPU times fell. The initial A runs were
slow and concurrent load varied, so these results do not show a speedup.
