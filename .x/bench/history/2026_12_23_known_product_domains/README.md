# Reduce delayed quotations of products with known domains

Release A (f8b36ac95) and B (the [change](../../../decisions/3619_known_product_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5375 and 1.5425 seconds
of user CPU. Maximum resident sizes were 204931072 and 204734464
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9675
and 2.9800 seconds with peak resident sizes of 286621696 and 287064064 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0100 and 0.9675 seconds
with peak resident sizes of 204308480 and 204374016 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.8675 and 1.9225 seconds
with peak resident sizes of 286179328 and 285392896 bytes.

User CPU changed by 0.3% and -4.2% for Substitution, and by
0.4% and 2.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
