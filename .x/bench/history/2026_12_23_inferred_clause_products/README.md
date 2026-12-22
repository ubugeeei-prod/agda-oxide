# Recover written products of direct clause arguments

Release A (fd06240a8) and B (the [change](../../../decisions/3614_inferred_clause_products.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2525 and 1.2075 seconds
of user CPU. Maximum resident sizes were 204947456 and 206422016
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.1125
and 2.2375 seconds with peak resident sizes of 286638080 and 289046528 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4575 and 1.5125 seconds
with peak resident sizes of 205684736 and 204947456 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0050 and 1.9400 seconds
with peak resident sizes of 286818304 and 285294592 bytes.

User CPU changed by -3.6% and 3.8% for Substitution, and by
5.9% and -3.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
