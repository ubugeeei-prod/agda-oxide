# Keep open product components under the original binder

Release A (87be4179a) and B (the [change](../../../decisions/3617_open_product_components.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2025 and 1.1050 seconds
of user CPU. Maximum resident sizes were 204800000 and 206290944
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0275
and 2.9925 seconds with peak resident sizes of 286539776 and 286310400 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9450 and 0.9800 seconds
with peak resident sizes of 204406784 and 204668928 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.5850 and 2.3550 seconds
with peak resident sizes of 287260672 and 286785536 bytes.

User CPU changed by -8.1% and 3.7% for Substitution, and by
-1.2% and -8.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
