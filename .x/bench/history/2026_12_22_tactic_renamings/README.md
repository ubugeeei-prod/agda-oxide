# Skip plain renamings when retaining tactic operands

Release A (f6899b1f3) and B (the [change](../../../decisions/3610_tactic_renamings.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.9425 and 0.9325 seconds
of user CPU. Maximum resident sizes were 204423168 and 204292096
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.4000
and 2.4875 seconds with peak resident sizes of 285376512 and 285278208 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1450 and 1.1500 seconds
with peak resident sizes of 204439552 and 204603392 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3300 and 2.3025 seconds
with peak resident sizes of 285392896 and 285081600 bytes.

User CPU changed by -1.1% and 0.4% for Substitution, and by
3.6% and -1.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
