# Restrict an independent record input of a shared metavariable

Release A (8daa7682b) and B (the [change](../../../decisions/2847_independent_record_inputs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8225 and 0.8300 seconds
of user CPU. Maximum resident sizes were 201965568 and 201883648
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7875
and 1.7875 seconds with peak resident sizes of 290258944 and 290242560 bytes.
