# Infer transported functions before introducing hidden inputs

Release A (08688b7d5) and B (the [change](../../../decisions/2846_transport_hidden_functions.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1375 and 1.1275 seconds
of user CPU. Maximum resident sizes were 202244096 and 202407936
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.0875
and 2.3325 seconds with peak resident sizes of 291192832 and 293240832 bytes.
