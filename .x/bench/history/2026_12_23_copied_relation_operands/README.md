# Recover fixed arguments of a copied relation operand

Release A (1ef4e711d) and B (the [change](../../../decisions/3627_copied_relation_operands.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4700 and 1.4375 seconds
of user CPU. Maximum resident sizes were 204734464 and 204963840
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0550
and 3.0500 seconds with peak resident sizes of 286900224 and 286474240 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9575 and 0.9500 seconds
with peak resident sizes of 204439552 and 204439552 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0475 and 3.0450 seconds
with peak resident sizes of 287473664 and 286392320 bytes.

User CPU changed by -2.2% and -0.8% for Substitution, and by
-0.2% and -0.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.
