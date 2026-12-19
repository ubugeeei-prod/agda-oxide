# Resolve pattern family levels in the enclosing declaration

Release A (c9358c708) and B (the [change](../../../decisions/2835_pattern_family_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8400 and 0.8425 seconds
of user CPU. Maximum resident sizes were 201834496 and 201867264
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8225
and 1.8200 seconds with peak resident sizes of 289964032 and 291700736 bytes.
