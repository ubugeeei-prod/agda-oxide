# Reuse checked subterms within an inferred erasure solution

Release A (e05f92ac3) and B (the [change](../../../decisions/2763_shared_erasure_checks.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8175 and 0.8225 seconds
of user CPU. Maximum resident sizes were 201228288 and 201277440
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8400
and 1.8050 seconds with peak resident sizes of 288047104 and 289800192 bytes.
