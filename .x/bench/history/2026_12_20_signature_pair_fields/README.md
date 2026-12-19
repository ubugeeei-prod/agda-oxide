# Keep expanded fields with the signature that owns the pair

Release A (f2f3e66eb) and B (the [change](../../../decisions/2843_signature_pair_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9750 and 1.0375 seconds
of user CPU. Maximum resident sizes were 202162176 and 202719232
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3100
and 2.5200 seconds with peak resident sizes of 291422208 and 293797888 bytes.
