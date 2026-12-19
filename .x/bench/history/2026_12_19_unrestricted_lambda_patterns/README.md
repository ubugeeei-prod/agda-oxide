# Parse unrestricted patterns in lambda groups

Release A (4e9ac94cf) and B (the [change](../../../decisions/2792_unrestricted_lambda_patterns.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8325 and 0.8475 seconds
of user CPU. Maximum resident sizes were 201801728 and 201768960
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8400
and 1.8150 seconds with peak resident sizes of 291618816 and 289767424 bytes.
