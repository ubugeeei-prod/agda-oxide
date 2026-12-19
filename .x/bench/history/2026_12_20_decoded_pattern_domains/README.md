# Wait for a code before matching on its interpretation

Release A (5ca76fafc) and B (the [change](../../../decisions/2837_decoded_pattern_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1200 and 1.0475 seconds
of user CPU. Maximum resident sizes were 202539008 and 202178560
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6025
and 2.6200 seconds with peak resident sizes of 291061760 and 293650432 bytes.
