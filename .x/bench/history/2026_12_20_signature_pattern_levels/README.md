# Let signature pattern families use the equality proof

Release A (0a986c2d5) and B (the [change](../../../decisions/2841_signature_pattern_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8525 and 0.8875 seconds
of user CPU. Maximum resident sizes were 201900032 and 201916416
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8775
and 1.8850 seconds with peak resident sizes of 290062336 and 290045952 bytes.
