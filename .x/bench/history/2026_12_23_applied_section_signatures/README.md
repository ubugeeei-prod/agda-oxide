# Preserve family calls in the remaining domains of a copied section

Release A (820b1e16a) and B (the [change](../../../decisions/3737_applied_section_signatures.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6825 and 1.6900 seconds
of user CPU. Maximum resident sizes were 205537280 and 205193216
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.3150
and 3.2775 seconds with peak resident sizes of 289062912 and 288931840 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.7300 and 1.7125 seconds
with peak resident sizes of 205078528 and 205111296 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1650 and 3.1825 seconds
with peak resident sizes of 289652736 and 290324480 bytes.

User CPU changed by 0.4% and -1.0% for Substitution, and by
-1.1% and 0.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
