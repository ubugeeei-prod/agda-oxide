# Recover written products for constant lambda arguments

Release A (fc28718e9) and B (the [change](../../../decisions/3613_inferred_lambda_products.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2725 and 1.0200 seconds
of user CPU. Maximum resident sizes were 204980224 and 204603392
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.3050
and 2.4300 seconds with peak resident sizes of 287227904 and 287784960 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9025 and 0.9100 seconds
with peak resident sizes of 204292096 and 204259328 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7975 and 1.8150 seconds
with peak resident sizes of 285065216 and 285081600 bytes.

User CPU changed by -19.8% and 0.8% for Substitution, and by
5.4% and 1.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
