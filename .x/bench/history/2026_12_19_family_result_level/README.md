# Infer a family result level after resolving applications

Release A (27ce491cd) and B (the [change](../../../decisions/2799_family_result_level.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8150 and 0.8175 seconds
of user CPU. Maximum resident sizes were 201785344 and 201785344
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.7900
and 1.7875 seconds with peak resident sizes of 289865728 and 289964032 bytes.
