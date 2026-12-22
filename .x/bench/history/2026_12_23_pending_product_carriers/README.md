# Inspect a product over a pending carrier

Release A (49834c0b0) and B (the [change](../../../decisions/3628_pending_product_carriers.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5400 and 1.5725 seconds
of user CPU. Maximum resident sizes were 205094912 and 204914688
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5950
and 2.8400 seconds with peak resident sizes of 286605312 and 286883840 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2250 and 1.2800 seconds
with peak resident sizes of 204652544 and 204619776 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.9175 and 1.9300 seconds
with peak resident sizes of 285425664 and 285179904 bytes.

User CPU changed by 2.1% and 4.5% for Substitution, and by
9.4% and 0.7% for Function-universe. These controls include
other activity on the host and establish no general speedup.
