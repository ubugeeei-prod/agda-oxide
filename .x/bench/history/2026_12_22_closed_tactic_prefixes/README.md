# Preserve arguments across closed tactic aliases

Release A (b86180f51) and B (the [change](../../../decisions/3609_closed_tactic_prefixes.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5675 and 1.5775 seconds
of user CPU. Maximum resident sizes were 204619776 and 204652544
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0850
and 3.0950 seconds with peak resident sizes of 285278208 and 285442048 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4150 and 1.3550 seconds
with peak resident sizes of 204701696 and 205373440 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.2900 and 2.3225 seconds
with peak resident sizes of 286130176 and 285540352 bytes.

User CPU changed by 0.6% and -4.2% for Substitution, and by
0.3% and 1.4% for Function-universe. These controls include
other activity on the host and establish no general speedup.
